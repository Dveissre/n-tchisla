/* Web Worker for n-Tchisla solver with LRU SolverCache and streaming batch updates. */
"use strict";

importScripts("./solver.js");

const {
  SearchTimeout,
  SolverConfig,
  AllSolutionsSolver,
  SolverCache,
  formatDigitsLabel,
  normalizeDigits,
  parseDigits,
  parseRange,
} = self.NTchislaSolver;

const MAX_TARGETS_PER_REQUEST = 500;
const MAX_CACHED_SOLVERS = 36;
const MAX_CACHED_ALL_SOLVERS = 12;
const MAX_DIGIT_COUNT = 30;
const DEFAULT_MAX_ALL_SOLUTIONS = 200;
const BATCH_FLUSH_COUNT = 16;
const BATCH_FLUSH_MS = 45;

const SOLVER_CACHE = new SolverCache(MAX_CACHED_SOLVERS);
const ALL_SOLVER_CACHE = new SolverCache(MAX_CACHED_ALL_SOLVERS, AllSolutionsSolver);

function formatOpsLabel(params) {
  const ops = ["+", "−", "×", "÷"];
  if (params.allowConcat) ops.push("拼接");
  if (params.allowPow) ops.push(params.allowFracExp ? "^" : "^(整数)");
  if (params.allowFact) ops.push("!");
  if (params.allowSqrt) ops.push(params.asciiOps ? "sqrt" : "√");
  if (params.allowUnaryMinus) ops.push("一元-");
  return ops.join(" ");
}

function clampInt(raw, def, min, max) {
  const n = Number(raw);
  if (!Number.isFinite(n)) return def;
  return Math.max(min, Math.min(Math.floor(n), max));
}

function extractParams(body) {
  return {
    allowPow: body.allow_pow !== undefined ? Boolean(body.allow_pow) : true,
    allowFact: body.allow_fact !== undefined ? Boolean(body.allow_fact) : true,
    allowSqrt: body.allow_sqrt !== undefined ? Boolean(body.allow_sqrt) : true,
    allowConcat: body.allow_concat !== undefined ? Boolean(body.allow_concat) : true,
    allowFracExp: body.allow_frac_exp !== undefined ? Boolean(body.allow_frac_exp) : true,
    allowUnaryMinus: body.allow_unary_minus !== undefined ? Boolean(body.allow_unary_minus) : false,
    asciiOps: body.ascii_ops !== undefined ? Boolean(body.ascii_ops) : false,
    maxVal: clampInt(body.max_val, 10000000, 1000, 10000000000),
    maxDen: clampInt(body.max_den, 5040, 10, 100000),
    maxFact: clampInt(body.max_fact, 10, 3, 15),
    dpLevel: clampInt(body.dp_level, 4, 1, 6),
  };
}

function parseTimeout(rawTimeout) {
  if (rawTimeout !== null && rawTimeout !== undefined && rawTimeout !== "") {
    const tVal = Number(rawTimeout);
    if (Number.isFinite(tVal) && tVal > 0) {
      return Math.min(tVal, 300);
    }
  }
  return null;
}

function handleSolve(requestId, body) {
  const rawTarget = String(body && body.target !== undefined ? body.target : "").trim();
  if (!rawTarget) {
    self.postMessage({
      type: "error",
      requestId,
      error: "请输入目标数字或范围（如 100、2025、0..100 或 1,5,10..20）。",
    });
    return;
  }

  let targets;
  try {
    targets = parseRange(rawTarget, MAX_TARGETS_PER_REQUEST + 1);
  } catch (err) {
    self.postMessage({
      type: "error",
      requestId,
      error: "无法解析目标：" + rawTarget,
    });
    return;
  }

  if (targets.length === 0) {
    self.postMessage({ type: "error", requestId, error: "目标范围为空。" });
    return;
  }
  if (targets.length > MAX_TARGETS_PER_REQUEST) {
    self.postMessage({
      type: "error",
      requestId,
      error: "单次最多查询 " + MAX_TARGETS_PER_REQUEST + " 个目标。",
    });
    return;
  }

  const allSingle = Boolean(body.all_single_digits || body.allSingleDigits);
  let digitSets;
  if (allSingle) {
    digitSets = [[1], [2], [3], [4], [5], [6], [7], [8], [9]];
  } else if (body.digits !== undefined && body.digits !== null) {
    try {
      const ds = typeof body.digits === "string"
        ? parseDigits(body.digits)
        : normalizeDigits(body.digits);
      digitSets = [ds];
    } catch (err) {
      self.postMessage({
        type: "error",
        requestId,
        error: "请至少选择一个有效数字 0–9。",
      });
      return;
    }
  } else {
    self.postMessage({ type: "error", requestId, error: "请至少选择一个数字 0–9。" });
    return;
  }

  const exactN = body.exact_n !== undefined && body.exact_n !== null ? Number(body.exact_n) : null;
  if (exactN !== null) {
    if (!Number.isInteger(exactN) || exactN < 1 || exactN > MAX_DIGIT_COUNT) {
      self.postMessage({
        type: "error",
        requestId,
        error: "精确总位数必须在 1–" + MAX_DIGIT_COUNT + " 之间。",
      });
      return;
    }
  }

  const maxN = Number(body.max_n !== undefined ? body.max_n : 12);
  if (!Number.isInteger(maxN) || maxN < 1 || maxN > MAX_DIGIT_COUNT) {
    self.postMessage({
      type: "error",
      requestId,
      error: "位数上限必须在 1–" + MAX_DIGIT_COUNT + " 之间。",
    });
    return;
  }

  const totalCount = digitSets.length * targets.length;
  if (totalCount > MAX_TARGETS_PER_REQUEST) {
    self.postMessage({
      type: "error",
      requestId,
      error: "总查询条数不能超过 " + MAX_TARGETS_PER_REQUEST + "。",
    });
    return;
  }

  const timeout = parseTimeout(body.timeout);
  const params = extractParams(body);
  const ops = formatOpsLabel(params);
  const dedup = exactN === null;
  const tAll = performance.now();

  self.postMessage({
    type: "start",
    requestId,
    totalCount,
    ops,
  });

  let solvedCount = 0;
  let doneCount = 0;
  let batch = [];
  let lastFlush = tAll;

  function flushBatch(force) {
    if (batch.length === 0) return;
    const now = performance.now();
    if (force || batch.length >= BATCH_FLUSH_COUNT || now - lastFlush >= BATCH_FLUSH_MS) {
      self.postMessage({
        type: "batch",
        requestId,
        items: batch,
        doneCount,
        totalCount,
        solvedCount,
        elapsedMs: now - tAll,
      });
      batch = [];
      lastFlush = now;
    }
  }

  for (let di = 0; di < digitSets.length; di++) {
    const ds = digitSets[di];
    const cfg = new SolverConfig({
      digits: ds,
      allowPow: params.allowPow,
      allowFact: params.allowFact,
      allowSqrt: params.allowSqrt,
      allowConcat: params.allowConcat,
      allowFracExp: params.allowFracExp,
      allowUnaryMinus: params.allowUnaryMinus,
      maxVal: params.maxVal,
      maxDen: params.maxDen,
      maxFact: params.maxFact,
      maxDpLevel: params.dpLevel,
      dedupAcrossLevels: dedup,
      asciiOps: params.asciiOps,
    });
    const dlabel = formatDigitsLabel(ds);
    const solver = SOLVER_CACHE.get(cfg);

    for (let ti = 0; ti < targets.length; ti++) {
      const target = targets[ti];
      const targetStr = String(target);
      const t0 = performance.now();
      let item;

      try {
        if (exactN !== null) {
          const expr = solver.solveExact(target, exactN, { timeout });
          const ms = performance.now() - t0;
          if (expr !== null) {
            solvedCount += 1;
            item = {
              digits: ds,
              digits_label: dlabel,
              tchisla_n: ds.length,
              target: targetStr,
              solved: true,
              timed_out: false,
              k: exactN,
              k_label: "k=" + exactN,
              expr: expr.format(params.asciiOps),
              dedup_across_levels: dedup,
              ms,
            };
          } else {
            item = {
              digits: ds,
              digits_label: dlabel,
              tchisla_n: ds.length,
              target: targetStr,
              solved: false,
              timed_out: false,
              k: null,
              k_label: "k=" + exactN,
              expr: null,
              dedup_across_levels: dedup,
              ms,
            };
          }
        } else {
          const res = solver.solveMin(target, { maxN, timeout });
          const ms = performance.now() - t0;
          if (res !== null) {
            solvedCount += 1;
            item = {
              digits: ds,
              digits_label: dlabel,
              tchisla_n: ds.length,
              target: targetStr,
              solved: true,
              timed_out: false,
              k: res.k,
              k_label: "k=" + res.k,
              expr: res.expr.format(params.asciiOps),
              dedup_across_levels: dedup,
              ms,
            };
          } else {
            item = {
              digits: ds,
              digits_label: dlabel,
              tchisla_n: ds.length,
              target: targetStr,
              solved: false,
              timed_out: false,
              k: null,
              k_label: "≤" + maxN,
              expr: null,
              dedup_across_levels: dedup,
              ms,
            };
          }
        }
      } catch (err) {
        const ms = performance.now() - t0;
        if (err instanceof SearchTimeout || (err && err.name === "SearchTimeout")) {
          item = {
            digits: ds,
            digits_label: dlabel,
            tchisla_n: ds.length,
            target: targetStr,
            solved: false,
            timed_out: true,
            k: null,
            k_label: "超时",
            expr: null,
            dedup_across_levels: dedup,
            ms,
          };
        } else {
          self.postMessage({
            type: "error",
            requestId,
            error: "求解内部错误：" + (err && err.message ? err.message : String(err)),
          });
          return;
        }
      }

      doneCount += 1;
      batch.push(item);
      flushBatch(false);
    }
  }

  flushBatch(true);
  const totalMs = performance.now() - tAll;
  self.postMessage({
    type: "done",
    requestId,
    solvedCount,
    totalCount,
    totalMs,
    ops,
  });
}

function handleSolveAll(requestId, rowId, body) {
  let target;
  try {
    const parsed = parseRange(String(body.target), 1);
    if (parsed.length !== 1) throw new Error("single target required");
    target = parsed[0];
  } catch (err) {
    self.postMessage({ type: "allError", requestId, rowId, error: "无效目标值。" });
    return;
  }

  let ds;
  try {
    ds = normalizeDigits(body.digits);
  } catch (err) {
    self.postMessage({ type: "allError", requestId, rowId, error: "无效数字集合。" });
    return;
  }

  const k = Number(body.k);
  if (!Number.isInteger(k) || k < 1 || k > MAX_DIGIT_COUNT) {
    self.postMessage({ type: "allError", requestId, rowId, error: "无效位数 k。" });
    return;
  }

  const params = extractParams(body);
  const dedup = body.dedup_across_levels !== undefined ? Boolean(body.dedup_across_levels) : true;
  const timeout = parseTimeout(body.timeout);
  const maxSolutions = clampInt(body.max_solutions, DEFAULT_MAX_ALL_SOLUTIONS, 1, 1000);

  const cfg = new SolverConfig({
    digits: ds,
    allowPow: params.allowPow,
    allowFact: params.allowFact,
    allowSqrt: params.allowSqrt,
    allowConcat: params.allowConcat,
    allowFracExp: params.allowFracExp,
    allowUnaryMinus: params.allowUnaryMinus,
    maxVal: params.maxVal,
    maxDen: params.maxDen,
    maxFact: params.maxFact,
    maxDpLevel: params.dpLevel,
    dedupAcrossLevels: dedup,
    asciiOps: params.asciiOps,
  });

  const t0 = performance.now();
  let pending = [];
  let count = 0;
  let lastFlush = t0;

  function flush(force) {
    if (pending.length === 0) return;
    const now = performance.now();
    if (force || pending.length >= BATCH_FLUSH_COUNT || now - lastFlush >= BATCH_FLUSH_MS) {
      self.postMessage({
        type: "allBatch",
        requestId,
        rowId,
        items: pending,
        count,
        elapsedMs: now - t0,
      });
      pending = [];
      lastFlush = now;
    }
  }

  try {
    const solver = ALL_SOLVER_CACHE.get(cfg);
    const res = solver.solveAllExact(target, k, {
      timeout,
      maxSolutions,
      asciiOps: params.asciiOps,
      onSolution: (entry) => {
        count += 1;
        pending.push(entry.formatted);
        flush(false);
      },
    });
    flush(true);
    self.postMessage({
      type: "allDone",
      requestId,
      rowId,
      count: res.solutions.length,
      totalMs: performance.now() - t0,
      truncated: res.truncated,
      timedOut: res.timedOut,
      maxSolutions,
    });
  } catch (err) {
    self.postMessage({
      type: "allError",
      requestId,
      rowId,
      error: "搜索全部解失败：" + (err && err.message ? err.message : String(err)),
    });
  }
}

self.onmessage = function (event) {
  const msg = event.data;
  if (!msg || typeof msg !== "object") return;
  if (msg.type === "solve") {
    handleSolve(msg.requestId, msg.payload);
  } else if (msg.type === "solveAll") {
    handleSolveAll(msg.requestId, msg.rowId, msg.payload);
  } else if (msg.type === "clearCache") {
    SOLVER_CACHE.clear();
    ALL_SOLVER_CACHE.clear();
  }
};
