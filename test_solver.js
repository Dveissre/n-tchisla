"use strict";

const assert = require("node:assert/strict");
const { performance } = require("node:perf_hooks");
const {
  SearchTimeout,
  SolverConfig,
  ExprTree,
  TchislaSolver,
  AllSolutionsSolver,
  SolverCache,
  canonicalKey,
  exactIroot,
  parseDigits,
  parseRange,
  formatDigitsLabel,
} = require("./solver.js");

function checkSolution(expr, digits, expectedK, expectedTarget, cfg) {
  const val = expr.evaluate();
  const targetB = BigInt(expectedTarget);
  assert.equal(val.den, 1n, `Non-integer value ${val.num}/${val.den}`);
  assert.equal(val.num, targetB, `Value mismatch: ${expr.format(false)} == ${val.num} != ${targetB}`);
  assert.equal(expr.digitCount, expectedK, `digitCount mismatch: ${expr.digitCount} != ${expectedK}`);

  const s = expr.format(false);
  const allowedChars = new Set(digits.map(String));
  const digitsFound = s.match(/\d/g) || [];
  assert.equal(digitsFound.length, expectedK, `Digit count mismatch in ${s}`);
  for (const ch of digitsFound) {
    assert.ok(allowedChars.has(ch), `Disallowed digit '${ch}' in ${s} for {${digits.join(",")}}`);
  }
  // No multi-digit number may start with 0
  const tokens = s.match(/\d+/g) || [];
  for (const tok of tokens) {
    if (tok.length > 1) {
      assert.ok(!tok.startsWith("0"), `Leading zero in ${s}`);
    }
  }
  if (!cfg.allowPow) assert.ok(!s.includes("^"), `Disallowed ^ in ${s}`);
  if (!cfg.allowFact) assert.ok(!s.includes("!"), `Disallowed ! in ${s}`);
  if (!cfg.allowSqrt) assert.ok(!s.includes("√"), `Disallowed √ in ${s}`);
  if (!cfg.allowConcat) assert.ok(!/\d\d/.test(s), `Disallowed concat in ${s}`);
  return s;
}

const tests = [];
function test(name, fn) {
  tests.push({ name, fn });
}

test("parseDigits & parseRange", () => {
  assert.deepEqual(parseDigits("6,8"), [6, 8]);
  assert.deepEqual(parseDigits("86"), [6, 8]);
  assert.deepEqual(parseDigits("3, 1, 2, 1"), [1, 2, 3]);
  assert.deepEqual(parseDigits("4"), [4]);
  assert.throws(() => parseDigits(""));
  assert.throws(() => parseDigits("6a8"));

  assert.deepEqual(parseRange("100"), [100]);
  assert.deepEqual(parseRange("1,5,10..12"), [1, 5, 10, 11, 12]);
  assert.deepEqual(parseRange("0:3"), [0, 1, 2, 3]);
  assert.deepEqual(parseRange("-2..1"), [-2, -1, 0, 1]);
  assert.deepEqual(parseRange("111111111111111111"), [111111111111111111n]);
  assert.throws(() => parseRange("10abc"));
  assert.throws(() => parseRange("0..1000", 500));
});

test("exactIroot (Number and BigInt)", () => {
  assert.equal(exactIroot(0, 2), 0);
  assert.equal(exactIroot(1, 5), 1);
  assert.equal(exactIroot(16, 2), 4);
  assert.equal(exactIroot(16, 4), 2);
  assert.equal(exactIroot(27, 3), 3);
  assert.equal(exactIroot(28, 3), -1);
  assert.equal(exactIroot(3n ** 40n, 40), 3);
  assert.equal(exactIroot(3n ** 40n + 1n, 40), -1);
  assert.equal(exactIroot(4n ** 24n, 2), 4 ** 12);
});

test("2-Tchisla {6, 8} -> 100, 68, 2025", () => {
  const cfg = new SolverConfig({ digits: [6, 8] });
  const solver = new TchislaSolver(cfg);

  const r100 = solver.solveMin(100, { maxN: 6 });
  assert.ok(r100 !== null);
  assert.ok(r100.k <= 4, `Expected k <= 4 for {6,8} -> 100, got ${r100.k}`);
  checkSolution(r100.expr, [6, 8], r100.k, 100, cfg);

  const r68 = solver.solveMin(68, { maxN: 3 });
  assert.ok(r68 !== null);
  assert.equal(r68.k, 2);
  checkSolution(r68.expr, [6, 8], 2, 68, cfg);

  const r2025 = solver.solveMin(2025, { maxN: 6 });
  assert.ok(r2025 !== null);
  checkSolution(r2025.expr, [6, 8], r2025.k, 2025, cfg);
});

test("3-Tchisla {1, 2, 3} -> 2026 & {0, 6} leading zero rule", () => {
  const cfg06 = new SolverConfig({ digits: [0, 6], dedupAcrossLevels: false });
  const solver06 = new TchislaSolver(cfg06);

  const e60 = solver06.solveExact(60, 2);
  assert.ok(e60 !== null);
  assert.equal(checkSolution(e60, [0, 6], 2, 60, cfg06), "60");

  const e6 = solver06.solveExact(6, 2);
  assert.ok(e6 !== null);
  const s6 = checkSolution(e6, [0, 6], 2, 6, cfg06);
  assert.notEqual(s6, "06");

  const cfg3 = new SolverConfig({ digits: [1, 2, 3] });
  const r2026 = new TchislaSolver(cfg3).solveMin(2026, { maxN: 6 });
  assert.ok(r2026 !== null);
  checkSolution(r2026.expr, [1, 2, 3], r2026.k, 2026, cfg3);
});

test("exact_n reuses smaller-level values", () => {
  const cfg = new SolverConfig({
    digits: [4],
    allowPow: false,
    allowFact: false,
    allowSqrt: false,
    dedupAcrossLevels: false,
  });
  const expr = new TchislaSolver(cfg).solveExact(4, 4);
  assert.ok(expr !== null);
  checkSolution(expr, [4], 4, 4, cfg);
});

test("feature toggles (+-*/, !, √, ^, concat, ascii)", () => {
  const cfgBasic = new SolverConfig({
    digits: [4],
    allowPow: false,
    allowFact: false,
    allowSqrt: false,
    allowConcat: false,
    dedupAcrossLevels: false,
  });
  const e24 = new TchislaSolver(cfgBasic).solveExact(24, 4);
  assert.ok(e24 !== null);
  checkSolution(e24, [4], 4, 24, cfgBasic);

  // Factorial chain: (3!)! = 720
  const cfgF = new SolverConfig({ digits: [3], allowPow: false, allowFact: true, allowSqrt: false });
  const r720 = new TchislaSolver(cfgF).solveMin(720, { maxN: 2 });
  assert.ok(r720 !== null);
  assert.equal(r720.k, 1);
  assert.equal(checkSolution(r720.expr, [3], 1, 720, cfgF), "(3!)!");

  // Sqrt + factorial chain: ((√9)!)! = 720
  const cfgSF = new SolverConfig({ digits: [9], allowPow: false, allowFact: true, allowSqrt: true });
  const r9 = new TchislaSolver(cfgSF).solveMin(720, { maxN: 2 });
  assert.ok(r9 !== null);
  assert.equal(r9.k, 1);
  checkSolution(r9.expr, [9], 1, 720, cfgSF);
  assert.ok(r9.expr.format(true).includes("sqrt("));

  // Sqrt disabled: d=9, k=1 cannot produce 3
  const cfgNS = new SolverConfig({ digits: [9], allowPow: true, allowFact: true, allowSqrt: false });
  assert.equal(new TchislaSolver(cfgNS).solveExact(3, 1), null);

  // Pow disabled vs enabled: {3} k=2 -> 27
  const cfgNP = new SolverConfig({ digits: [3], allowPow: false, allowFact: false, allowSqrt: false });
  assert.equal(new TchislaSolver(cfgNP).solveExact(27, 2), null);
  const cfgP = new SolverConfig({ digits: [3], allowPow: true, allowFact: false, allowSqrt: false });
  const e27 = new TchislaSolver(cfgP).solveExact(27, 2);
  assert.ok(e27 !== null);
  checkSolution(e27, [3], 2, 27, cfgP);

  // {6, 8} -> 2025 with ^ ! √ disabled
  const cfg68Basic = new SolverConfig({
    digits: [6, 8],
    allowPow: false,
    allowFact: false,
    allowSqrt: false,
  });
  const r68Basic = new TchislaSolver(cfg68Basic).solveMin(2025, { maxN: 8 });
  assert.ok(r68Basic !== null);
  checkSolution(r68Basic.expr, [6, 8], r68Basic.k, 2025, cfg68Basic);
});

test("zero digit with factorial (0!)", () => {
  const cfg = new SolverConfig({ digits: [0], allowPow: true, allowFact: true, allowSqrt: true });
  const res = new TchislaSolver(cfg).solveMin(6, { maxN: 4 });
  assert.ok(res !== null);
  assert.equal(res.k, 3);
  checkSolution(res.expr, [0], 3, 6, cfg);
});

test("Four Fours 0..50 (including 33 via √(√(√(4^4!))))", () => {
  const cfg = new SolverConfig({ digits: [4], dedupAcrossLevels: false });
  const solver = new TchislaSolver(cfg);
  const unsolved = [];
  let expr33 = null;
  for (let t = 0; t <= 50; t++) {
    const expr = solver.solveExact(t, 4);
    if (expr === null) {
      unsolved.push(t);
    } else {
      const s = checkSolution(expr, [4], 4, t, cfg);
      if (t === 33) expr33 = s;
    }
  }
  assert.ok(expr33 !== null, "Four Fours failed on 33");
  // Match Python reference: 0..38 and 40..50 all solved (only 39 unsolved without decimal/gamma)
  assert.deepEqual(unsolved, [39]);
});

test("1-Tchisla 2025 for all digits 1..9", () => {
  for (let d = 1; d <= 9; d++) {
    const cfg = new SolverConfig({ digits: [d] });
    const res = new TchislaSolver(cfg).solveMin(2025, { maxN: 9 });
    assert.ok(res !== null, `1-Tchisla failed on d=${d} -> 2025`);
    checkSolution(res.expr, [d], res.k, 2025, cfg);
  }
});

test("MITM matches full DP on {2} and {6, 8}", () => {
  const targets = [17, 42, 100, 256, 720, 1000, 2025];
  for (const ds of [[2], [6, 8]]) {
    const sFull = new TchislaSolver(
      new SolverConfig({ digits: ds, maxDpLevel: 5, dpBuildLimit: 100000, adaptiveDpThreshold: 0 })
    );
    const sMitm = new TchislaSolver(
      new SolverConfig({ digits: ds, maxDpLevel: 3, dpBuildLimit: 0, adaptiveDpThreshold: 0 })
    );
    for (const t of targets) {
      const r1 = sFull.solveMin(t, { maxN: 5 });
      const r2 = sMitm.solveMin(t, { maxN: 5 });
      assert.equal(r1 === null, r2 === null, `Mismatch presence d={${ds}} t=${t}`);
      if (r1 !== null && r2 !== null) {
        assert.equal(r1.k, r2.k, `Mismatch min k d={${ds}} t=${t}: ${r1.k} vs ${r2.k}`);
        checkSolution(r2.expr, ds, r2.k, t, sMitm.cfg);
      }
    }
  }
});

test("negative target and unary minus", () => {
  const cfg = new SolverConfig({ digits: [5], allowPow: false, allowFact: false, allowSqrt: false });
  const res = new TchislaSolver(cfg).solveMin(-50, { maxN: 4 });
  assert.ok(res !== null);
  checkSolution(res.expr, [5], res.k, -50, cfg);

  const cfgU = new SolverConfig({
    digits: [2],
    allowPow: true,
    allowFact: false,
    allowSqrt: false,
    allowUnaryMinus: true,
  });
  const resU = new TchislaSolver(cfgU).solveMin(2025, { maxN: 7 });
  assert.ok(resU !== null);
  checkSolution(resU.expr, [2], resU.k, 2025, cfgU);
});

test("high digit counts (k=15, k=16) and BigInt targets (18-digit, 20!)", () => {
  // k=16: 111111111111112 = 111111111111111 + 1
  const cfg1 = new SolverConfig({
    digits: [1],
    allowPow: false,
    allowFact: false,
    allowSqrt: false,
  });
  const r16 = new TchislaSolver(cfg1).solveMin(111111111111112, { maxN: 25, timeout: 5 });
  assert.ok(r16 !== null);
  assert.equal(r16.k, 16);
  checkSolution(r16.expr, [1], 16, 111111111111112, cfg1);

  // k=15 exact_n without concat: 1+1+...+1 = 15
  const cfgNoConcat = new SolverConfig({
    digits: [1],
    allowPow: false,
    allowFact: false,
    allowSqrt: false,
    allowConcat: false,
    dedupAcrossLevels: false,
  });
  const e15 = new TchislaSolver(cfgNoConcat).solveExact(15, 15, { timeout: 5 });
  assert.ok(e15 !== null);
  checkSolution(e15, [1], 15, 15, cfgNoConcat);

  // BigInt 18-digit target (> Number.MAX_SAFE_INTEGER): 111111111111111112 = 111111111111111111 + 1 (k=19)
  const bigTarget = 111111111111111112n;
  const r19 = new TchislaSolver(cfg1).solveExact(bigTarget, 19, { timeout: 5 });
  assert.ok(r19 !== null);
  checkSolution(r19, [1], 19, bigTarget, cfg1);

  // BigInt 20! = 2432902008176640000 via inverse factorial + {2, 0} -> 20! (k=2)
  const fact20 = 2432902008176640000n;
  const cfg20 = new SolverConfig({ digits: [0, 2] });
  const rFact20 = new TchislaSolver(cfg20).solveMin(fact20, { maxN: 4, timeout: 5 });
  assert.ok(rFact20 !== null);
  assert.equal(rFact20.k, 2);
  assert.equal(checkSolution(rFact20.expr, [0, 2], 2, fact20, cfg20), "20!");
});

test("SolverCache LRU eviction and SearchTimeout", () => {
  const cache = new SolverCache(2);
  const s1 = cache.get(new SolverConfig({ digits: [1] }));
  const s2 = cache.get(new SolverConfig({ digits: [2] }));
  assert.equal(cache.get(new SolverConfig({ digits: [1] })), s1);
  cache.get(new SolverConfig({ digits: [3] })); // evicts [2]
  assert.equal(cache.size, 2);
  assert.equal(cache.get(new SolverConfig({ digits: [1] })), s1);
  assert.notEqual(cache.get(new SolverConfig({ digits: [2] })), s2);
  assert.equal(formatDigitsLabel([6, 8]), "{6,8}");
  assert.equal(formatDigitsLabel([4]), "4");

  // SearchTimeout check
  const cfgSlow = new SolverConfig({ digits: [1, 2, 3, 4, 5], maxDpLevel: 5, dpBuildLimit: 100000 });
  assert.throws(() => {
    new TchislaSolver(cfgSlow).solveMin(99999999999n, { maxN: 10, timeout: 0.001 });
  }, SearchTimeout);
});

test("canonicalKey deduplicates algebraically equivalent expressions", () => {
  const C = (v, dc) => new ExprTree("C", { value: v, digitCount: dc || String(v).length });
  const bin = (op, l, r) => new ExprTree(op, { left: l, right: r, digitCount: l.digitCount + r.digitCount });

  // 6 + (6 + 88) == (88 + 6) + 6 == 88 + (6 + 6)
  const a1 = bin("+", C(6), bin("+", C(6), C(88)));
  const a2 = bin("+", bin("+", C(88), C(6)), C(6));
  const a3 = bin("+", C(88), bin("+", C(6), C(6)));
  assert.equal(canonicalKey(a1), canonicalKey(a2));
  assert.equal(canonicalKey(a2), canonicalKey(a3));

  // (a - b) + c == (a + c) - b == a - (b - c)
  const s1 = bin("+", bin("-", C(8), C(6)), C(4));
  const s2 = bin("-", bin("+", C(8), C(4)), C(6));
  const s3 = bin("-", C(8), bin("-", C(6), C(4)));
  assert.equal(canonicalKey(s1), canonicalKey(s2));
  assert.equal(canonicalKey(s2), canonicalKey(s3));

  // (a * b) / c == a * (b / c) == a / (c / b)
  const m1 = bin("/", bin("*", C(8), C(6)), C(4));
  const m2 = bin("*", C(8), bin("/", C(6), C(4)));
  const m3 = bin("/", C(8), bin("/", C(4), C(6)));
  assert.equal(canonicalKey(m1), canonicalKey(m2));
  assert.equal(canonicalKey(m2), canonicalKey(m3));

  // (a / b) / c == a / (b * c)
  const d1 = bin("/", bin("/", C(8), C(6)), C(4));
  const d2 = bin("/", C(8), bin("*", C(6), C(4)));
  assert.equal(canonicalKey(d1), canonicalKey(d2));

  // (6 - 8) * (6 - 8) == (8 - 6) * (8 - 6) and (6 - 8)^8 == (8 - 6)^8
  const sq1 = bin("*", bin("-", C(6), C(8)), bin("-", C(6), C(8)));
  const sq2 = bin("*", bin("-", C(8), C(6)), bin("-", C(8), C(6)));
  assert.equal(canonicalKey(sq1), canonicalKey(sq2));
  const p1 = bin("^", bin("-", C(6), C(8)), C(8));
  const p2 = bin("^", bin("-", C(8), C(6)), C(8));
  assert.equal(canonicalKey(p1), canonicalKey(p2));

  // Structurally distinct formulas stay distinct
  const fSum = bin("+", C(6), bin("+", C(6), C(88)));
  const fMul = bin("+", bin("*", C(6), C(6)), bin("*", C(8), C(8)));
  assert.notEqual(canonicalKey(fSum), canonicalKey(fMul));
});

test("AllSolutionsSolver finds deduplicated optimal solutions at k", () => {
  // {6, 8} -> 100 at k=4
  const cfg68 = new SolverConfig({ digits: [6, 8], dedupAcrossLevels: true });
  const all68 = new AllSolutionsSolver(cfg68);
  const r100 = all68.solveAllExact(100, 4, { maxSolutions: 100, timeout: 5 });
  assert.equal(r100.truncated, false);
  assert.equal(r100.timedOut, false);
  assert.ok(r100.solutions.length >= 8, `Expected >= 8 solutions for {6,8}->100 k=4, got ${r100.solutions.length}`);
  const canons100 = new Set();
  for (const s of r100.solutions) {
    checkSolution(s.expr, [6, 8], 4, 100, cfg68);
    assert.ok(!canons100.has(s.canon), `Duplicate canonical key: ${s.formatted}`);
    canons100.add(s.canon);
  }
  const formatted100 = r100.solutions.map((s) => s.formatted);
  assert.ok(formatted100.includes("6 + 6 + 88"));
  assert.ok(formatted100.includes("6 + 8 + 86"));
  assert.ok(formatted100.includes("6 * 6 + 8 * 8"));

  // Truncation check (maxSolutions=3)
  const rCap = all68.solveAllExact(100, 4, { maxSolutions: 3, timeout: 5 });
  assert.equal(rCap.solutions.length, 3);
  assert.equal(rCap.truncated, true);

  // {6, 8} -> 2025 at k=5
  const r2025 = all68.solveAllExact(2025, 5, { maxSolutions: 100, timeout: 5 });
  assert.equal(r2025.timedOut, false);
  assert.ok(r2025.solutions.length >= 10);
  for (const s of r2025.solutions) {
    checkSolution(s.expr, [6, 8], 5, 2025, cfg68);
  }

  // {4} -> 33 at k=4 (exact mode)
  const cfg4 = new SolverConfig({ digits: [4], dedupAcrossLevels: false });
  const r33 = new AllSolutionsSolver(cfg4).solveAllExact(33, 4, { maxSolutions: 50, timeout: 5 });
  assert.ok(r33.solutions.length >= 2);
  for (const s of r33.solutions) {
    checkSolution(s.expr, [4], 4, 33, cfg4);
  }
});

function runTests() {
  let passed = 0;
  for (const t of tests) {
    const t0 = performance.now();
    try {
      t.fn();
      const dt = (performance.now() - t0).toFixed(1);
      console.log(`PASS  ${t.name} (${dt} ms)`);
      passed += 1;
    } catch (err) {
      console.error(`FAIL  ${t.name}`);
      console.error(err);
      process.exitCode = 1;
    }
  }
  console.log(`\nTests: ${passed}/${tests.length} passed`);
  return passed === tests.length;
}

function runBenchmark() {
  console.log("\n=== Benchmark 1: 2-Tchisla & 3-Tchisla & 5-Tchisla & 10-Tchisla ===");
  const cases = [
    [[6, 8], 100, true, true, true],
    [[6, 8], 2025, true, true, true],
    [[6, 8], 2025, false, false, false],
    [[1, 2, 3], 2026, true, true, true],
    [[1, 2, 3, 4, 5], 99991, true, true, true],
    [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 2025, true, true, true],
  ];
  for (const [ds, target, p, f, sq] of cases) {
    const t0 = performance.now();
    const s = new TchislaSolver(
      new SolverConfig({ digits: ds, allowPow: p, allowFact: f, allowSqrt: sq })
    );
    const res = s.solveMin(target, { maxN: 9 });
    const dt = performance.now() - t0;
    const ops = `pow=${p ? 1 : 0} fact=${f ? 1 : 0} sqrt=${sq ? 1 : 0}`;
    const ans = res ? `k=${res.k}: ${res.expr.format(false)}` : "NO SOLUTION";
    console.log(`  ${ds.length}-Tchisla {${ds.join(",")}} -> ${target} (${ops}): ${ans}  (${dt.toFixed(1)} ms)`);
  }

  console.log("\n=== Benchmark 2: 1-Tchisla 2025 (d=1..9, all ops) ===");
  const tAll = performance.now();
  for (let d = 1; d <= 9; d++) {
    const td = performance.now();
    const s = new TchislaSolver(new SolverConfig({ digits: [d] }));
    const res = s.solveMin(2025, { maxN: 9 });
    const dt = performance.now() - td;
    console.log(`  d=${d} k=${res.k}: ${res.expr.format(false)}  (${dt.toFixed(1)} ms)`);
  }
  console.log(`Total: ${(performance.now() - tAll).toFixed(1)} ms`);
}

if (runTests()) {
  runBenchmark();
}
