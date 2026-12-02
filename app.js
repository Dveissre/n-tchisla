(() => {
  "use strict";

  const queryPanel = document.querySelector("#query-panel");
  const modeTabs = Array.from(document.querySelectorAll(".mode-tab"));
  const maxNWrap = document.querySelector("#max-n-wrap");
  const exactNWrap = document.querySelector("#exact-n-wrap");
  const maxNInput = document.querySelector("#max-n");
  const exactNInput = document.querySelector("#exact-n");
  const targetInput = document.querySelector("#target");
  const clearTargetBtn = document.querySelector("#clear-target");
  const solveBtn = document.querySelector("#solve-btn");
  const stopBtn = document.querySelector("#stop-btn");
  const digitPills = document.querySelector("#digit-pills");
  const digitButtons = Array.from(document.querySelectorAll(".digit-btn[data-digit]"));
  const allSingleBtn = document.querySelector("#btn-all-single");
  const clearDigitsBtn = document.querySelector("#btn-clear-digits");
  const digitModeTag = document.querySelector("#digit-mode-tag");
  const toggleCheckboxes = Array.from(document.querySelectorAll(".op-toggle input[type='checkbox']"));

  const emptyStage = document.querySelector("#empty-stage");
  const errorBox = document.querySelector("#error-box");
  const resultContent = document.querySelector("#result-content");
  const summaryStats = document.querySelector("#summary-stats");
  const filterBtns = document.querySelector("#filter-btns");
  const progressTrack = document.querySelector("#progress-track");
  const progressFill = document.querySelector("#progress-fill");
  const resultTableWrap = document.querySelector("#result-table-wrap");

  if (!queryPanel || !targetInput || !solveBtn || !stopBtn || !digitPills) {
    return;
  }

  const state = {
    selectedDigits: new Set([6, 8]),
    allSingle: false,
    mode: "min",
    filter: "all",
    running: false,
    stopped: false,
    requestId: 0,
    allRequestId: 0,
    activeAllRowId: null,
    lastPayload: null,
    results: [],
    rowById: new Map(),
    allSolMap: new Map(),
    solvedCount: 0,
    totalCount: 0,
    totalMs: 0,
    ops: "",
  };

  let worker = null;

  function createWorker() {
    const w = new Worker("./worker.js");
    w.onmessage = handleWorkerMessage;
    w.onerror = (event) => {
      const msg = "Worker 运行异常：" + (event.message || "请检查浏览器是否通过 HTTP 服务访问本页。");
      if (state.running) {
        state.running = false;
        syncRunButtons();
        showError(msg);
      } else if (state.activeAllRowId) {
        const entry = state.allSolMap.get(state.activeAllRowId);
        if (entry) {
          entry.loading = false;
          entry.error = msg;
          updateAllDrawer(state.activeAllRowId);
          updateRowAllButton(state.activeAllRowId);
        }
        state.activeAllRowId = null;
      }
      resetWorker();
    };
    return w;
  }

  function ensureWorker() {
    if (!worker) {
      worker = createWorker();
    }
    return worker;
  }

  function resetWorker() {
    if (worker) {
      worker.terminate();
      worker = null;
    }
    worker = createWorker();
  }

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function rowIdFor(r, index) {
    return index + ":" + r.digits_label + ":" + r.target;
  }

  function syncClearTarget() {
    clearTargetBtn.hidden = targetInput.value.length === 0;
  }

  function syncToggleUI(checkbox) {
    const label = checkbox.closest(".op-toggle");
    if (label) {
      label.classList.toggle("is-checked", checkbox.checked);
    }
  }

  function syncDigitUI() {
    for (const btn of digitButtons) {
      const d = Number(btn.dataset.digit);
      const active = !state.allSingle && state.selectedDigits.has(d);
      btn.classList.toggle("is-active", active);
      btn.setAttribute("aria-pressed", String(active));
    }
    allSingleBtn.classList.toggle("is-active", state.allSingle);
    allSingleBtn.setAttribute("aria-pressed", String(state.allSingle));

    if (state.allSingle) {
      digitModeTag.textContent = "1-Tchisla 逐个遍历 1–9";
    } else {
      const arr = Array.from(state.selectedDigits).sort((a, b) => a - b);
      if (arr.length === 0) {
        digitModeTag.textContent = "未选择数字";
      } else {
        digitModeTag.textContent = arr.length + "-Tchisla {" + arr.join(", ") + "}";
      }
    }
  }

  function setMode(nextMode) {
    if (nextMode !== "min" && nextMode !== "exact") return;
    state.mode = nextMode;
    queryPanel.dataset.mode = nextMode;
    for (const tab of modeTabs) {
      const active = tab.dataset.mode === nextMode;
      tab.classList.toggle("is-active", active);
      tab.setAttribute("aria-selected", String(active));
      tab.tabIndex = active ? 0 : -1;
    }
    maxNWrap.hidden = nextMode !== "min";
    exactNWrap.hidden = nextMode !== "exact";
  }

  function syncRunButtons() {
    solveBtn.hidden = state.running;
    stopBtn.hidden = !state.running;
  }

  function showError(message) {
    emptyStage.hidden = true;
    resultContent.hidden = true;
    errorBox.hidden = false;
    errorBox.textContent = message;
  }

  function allButtonLabel(rowId) {
    const entry = state.allSolMap.get(rowId);
    if (!entry) return "全部解";
    if (entry.loading) return "搜索中…";
    if (entry.open) return "收起";
    if (entry.done || entry.stopped) return "全部解 (" + entry.items.length + ")";
    return "全部解";
  }

  function updateRowAllButton(rowId) {
    const btn = resultTableWrap.querySelector(`.all-btn[data-all-row="${CSS.escape(rowId)}"]`);
    if (!btn) return;
    const entry = state.allSolMap.get(rowId);
    btn.textContent = allButtonLabel(rowId);
    btn.classList.toggle("is-open", Boolean(entry && entry.open));
  }

  function buildAllDrawerContent(rowId, entry) {
    const row = state.rowById.get(rowId);
    const kText = row ? "k=" + row.k : "";
    const wrap = document.createElement("div");
    wrap.className = "all-drawer";

    const head = document.createElement("div");
    head.className = "all-drawer-head";

    const meta = document.createElement("div");
    meta.className = "all-drawer-meta";

    const status = document.createElement("span");
    status.className = "all-drawer-status";
    if (entry.error) {
      status.classList.add("is-err");
      status.textContent = entry.error;
    } else if (entry.loading) {
      status.textContent =
        "正在搜索 " + kText + " 下的去重解 · 已找到 " + entry.items.length + " 个 · " + entry.totalMs.toFixed(1) + " ms";
    } else if (entry.stopped) {
      status.classList.add("is-warn");
      status.textContent =
        kText + " 已停止 · 已找到 " + entry.items.length + " 个去重解 · " + entry.totalMs.toFixed(1) + " ms";
    } else if (entry.timedOut) {
      status.classList.add("is-warn");
      status.textContent =
        kText + " 搜索超时 · 已找到 " + entry.items.length + " 个去重解 · " + entry.totalMs.toFixed(1) + " ms";
    } else if (entry.truncated) {
      status.textContent =
        kText + " 已达上限 " + entry.items.length + " 个去重解 · " + entry.totalMs.toFixed(1) + " ms";
    } else {
      status.classList.add("is-ok");
      status.textContent =
        kText + " 共 " + entry.items.length + " 个去重解 · " + entry.totalMs.toFixed(1) + " ms";
    }
    meta.append(status);

    const actions = document.createElement("div");
    actions.className = "all-drawer-actions";
    if (entry.loading) {
      const stopBtnEl = document.createElement("button");
      stopBtnEl.type = "button";
      stopBtnEl.className = "drawer-btn is-stop";
      stopBtnEl.dataset.stopAll = rowId;
      stopBtnEl.textContent = "停止";
      actions.append(stopBtnEl);
    } else {
      const closeBtnEl = document.createElement("button");
      closeBtnEl.type = "button";
      closeBtnEl.className = "drawer-btn";
      closeBtnEl.dataset.closeAll = rowId;
      closeBtnEl.textContent = "收起";
      actions.append(closeBtnEl);
    }

    head.append(meta, actions);
    wrap.append(head);

    if (entry.items.length > 0) {
      const list = document.createElement("ol");
      list.className = "sol-list";
      for (let i = 0; i < entry.items.length; i++) {
        const expr = entry.items[i];
        const li = document.createElement("li");
        li.className = "sol-item";

        const idxSpan = document.createElement("span");
        idxSpan.className = "sol-idx";
        idxSpan.textContent = String(i + 1);

        const exprSpan = document.createElement("span");
        exprSpan.className = "expr-cell sol-expr";
        exprSpan.textContent = expr;

        const copyBtn = document.createElement("button");
        copyBtn.type = "button";
        copyBtn.className = "copy-btn";
        copyBtn.dataset.copy = expr;
        copyBtn.textContent = "复制";

        li.append(idxSpan, exprSpan, copyBtn);
        list.append(li);
      }
      wrap.append(list);
    } else if (!entry.loading && !entry.error) {
      const emptyEl = document.createElement("div");
      emptyEl.className = "all-empty";
      emptyEl.textContent = "未找到其它等价去重解。";
      wrap.append(emptyEl);
    }

    return wrap;
  }

  function createAllDrawerRow(rowId, entry) {
    const tr = document.createElement("tr");
    tr.className = "all-sols-row";
    tr.dataset.allFor = rowId;
    const td = document.createElement("td");
    td.colSpan = 6;
    td.append(buildAllDrawerContent(rowId, entry));
    tr.append(td);
    return tr;
  }

  function updateAllDrawer(rowId) {
    const entry = state.allSolMap.get(rowId);
    const existing = resultTableWrap.querySelector(`tr.all-sols-row[data-all-for="${CSS.escape(rowId)}"]`);
    if (!entry || !entry.open) {
      if (existing) existing.remove();
      return;
    }
    const newRow = createAllDrawerRow(rowId, entry);
    if (existing) {
      existing.replaceWith(newRow);
    } else {
      const anchor = resultTableWrap.querySelector(`tr[data-row-id="${CSS.escape(rowId)}"]`);
      if (anchor) {
        anchor.after(newRow);
      }
    }
  }

  function createRowElement(r) {
    const tr = document.createElement("tr");
    tr.dataset.rowId = r._rowId;

    const tdDigits = document.createElement("td");
    tdDigits.className = "col-digits";
    tdDigits.textContent = r.digits_label;

    const tdTarget = document.createElement("td");
    tdTarget.className = "col-target";
    tdTarget.textContent = String(r.target);

    const tdK = document.createElement("td");
    tdK.className = "col-k";
    const badge = document.createElement("span");
    badge.className =
      "status-badge " +
      (r.solved ? "status-ok" : r.timed_out ? "status-warn" : "status-err");
    badge.textContent = r.k_label;
    tdK.append(badge);

    const tdExpr = document.createElement("td");
    tdExpr.className = "col-expr";
    if (r.solved) {
      const span = document.createElement("span");
      span.className = "expr-cell";
      span.textContent = r.expr;
      tdExpr.append(span);
    } else {
      const span = document.createElement("span");
      span.className = "no-sol" + (r.timed_out ? " is-timeout" : "");
      span.textContent = r.timed_out
        ? "搜索超时（可在高级选项调大超时或收窄参数）"
        : "无解";
      tdExpr.append(span);
    }

    const tdTime = document.createElement("td");
    tdTime.className = "col-time";
    tdTime.textContent = r.ms.toFixed(1) + " ms";

    const tdActions = document.createElement("td");
    tdActions.className = "col-copy";
    if (r.solved) {
      const group = document.createElement("div");
      group.className = "row-actions";

      if (r.k !== null) {
        const allBtn = document.createElement("button");
        allBtn.type = "button";
        allBtn.className = "all-btn";
        allBtn.dataset.allRow = r._rowId;
        allBtn.textContent = allButtonLabel(r._rowId);
        const entry = state.allSolMap.get(r._rowId);
        if (entry && entry.open) allBtn.classList.add("is-open");
        group.append(allBtn);
      }

      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "copy-btn";
      btn.dataset.copy = r.expr;
      btn.textContent = "复制";
      group.append(btn);

      tdActions.append(group);
    }

    tr.append(tdDigits, tdTarget, tdK, tdExpr, tdTime, tdActions);
    return tr;
  }

  function matchesFilter(r) {
    if (state.filter === "solved") return r.solved;
    if (state.filter === "unsolved") return !r.solved;
    return true;
  }

  function renderSummary() {
    const doneCount = state.results.length;
    const totalCount = state.totalCount || doneCount;
    const unsolvedCount = doneCount - state.solvedCount;

    let statusClass = "status-partial";
    let statusText = "已解 " + state.solvedCount + " / " + totalCount;
    if (state.running) {
      statusClass = "status-partial";
      statusText = "搜索中 " + doneCount + " / " + totalCount + " · 已解 " + state.solvedCount;
    } else if (state.stopped) {
      statusClass = "status-warn";
      statusText = "已停止 · 已解 " + state.solvedCount + " / " + doneCount;
    } else if (totalCount > 0 && state.solvedCount === totalCount) {
      statusClass = "status-ok";
    } else if (state.solvedCount === 0 && totalCount > 0) {
      statusClass = "status-err";
    }

    summaryStats.innerHTML =
      `<span class="status-badge ${statusClass}">${escapeHtml(statusText)}</span>` +
      `<span>耗时 <strong>${state.totalMs.toFixed(1)} ms</strong></span>` +
      (state.ops ? `<span class="summary-ops">${escapeHtml(state.ops)}</span>` : "");

    if (totalCount > 1 && doneCount > 0) {
      filterBtns.hidden = false;
      filterBtns.innerHTML =
        `<button type="button" data-f="all" class="${state.filter === "all" ? "is-active" : ""}">全部 (${doneCount})</button>` +
        `<button type="button" data-f="solved" class="${state.filter === "solved" ? "is-active" : ""}">已解 (${state.solvedCount})</button>` +
        `<button type="button" data-f="unsolved" class="${state.filter === "unsolved" ? "is-active" : ""}">无解 (${unsolvedCount})</button>`;
    } else {
      filterBtns.hidden = true;
    }

    if (state.running && totalCount > 1) {
      progressTrack.hidden = false;
      const pct = Math.min(100, Math.round((doneCount / totalCount) * 100));
      progressFill.style.width = pct + "%";
    } else {
      progressTrack.hidden = true;
    }
  }

  function ensureTableBody() {
    let tbody = resultTableWrap.querySelector("tbody");
    if (!tbody) {
      resultTableWrap.innerHTML =
        `<table class="res-table">` +
        `<thead><tr>` +
        `<th>数字集</th>` +
        `<th>目标</th>` +
        `<th>位数</th>` +
        `<th>表达式</th>` +
        `<th style="text-align:right;">耗时</th>` +
        `<th></th>` +
        `</tr></thead>` +
        `<tbody></tbody>` +
        `</table>`;
      tbody = resultTableWrap.querySelector("tbody");
    }
    return tbody;
  }

  function renderFullTable() {
    const filtered = state.results.filter(matchesFilter);
    if (filtered.length === 0) {
      if (state.running) {
        resultTableWrap.innerHTML = `<div class="empty-filter">正在计算…</div>`;
      } else {
        resultTableWrap.innerHTML = `<div class="empty-filter">当前筛选下无记录。</div>`;
      }
      return;
    }
    const tbody = ensureTableBody();
    const frag = document.createDocumentFragment();
    for (const r of filtered) {
      frag.append(createRowElement(r));
      const allEntry = state.allSolMap.get(r._rowId);
      if (allEntry && allEntry.open) {
        frag.append(createAllDrawerRow(r._rowId, allEntry));
      }
    }
    tbody.replaceChildren(frag);
  }

  function appendBatchToTable(items) {
    const toAppend = items.filter(matchesFilter);
    if (toAppend.length === 0) return;
    const tbody = ensureTableBody();
    const frag = document.createDocumentFragment();
    for (const r of toAppend) {
      frag.append(createRowElement(r));
    }
    tbody.append(frag);
  }

  function stopAllSearch() {
    if (!state.activeAllRowId) return;
    const rowId = state.activeAllRowId;
    state.allRequestId += 1;
    state.activeAllRowId = null;
    resetWorker();
    const entry = state.allSolMap.get(rowId);
    if (entry) {
      entry.loading = false;
      entry.stopped = true;
      updateAllDrawer(rowId);
      updateRowAllButton(rowId);
    }
  }

  function requestAllSolutions(rowId) {
    if (state.running) return;
    const row = state.rowById.get(rowId);
    if (!row || !row.solved || row.k === null) return;

    const existing = state.allSolMap.get(rowId);
    if (existing) {
      if (existing.loading) {
        stopAllSearch();
        return;
      }
      if (existing.done || existing.stopped) {
        existing.open = !existing.open;
        updateAllDrawer(rowId);
        updateRowAllButton(rowId);
        return;
      }
    }

    // If another row is currently running solveAll, stop it first
    if (state.activeAllRowId && state.activeAllRowId !== rowId) {
      stopAllSearch();
    }

    const entry = {
      open: true,
      loading: true,
      done: false,
      stopped: false,
      truncated: false,
      timedOut: false,
      error: null,
      items: [],
      totalMs: 0,
    };
    state.allSolMap.set(rowId, entry);
    state.allRequestId += 1;
    state.activeAllRowId = rowId;

    updateAllDrawer(rowId);
    updateRowAllButton(rowId);

    const base = state.lastPayload || {};
    const payload = {
      digits: row.digits,
      target: row.target,
      k: row.k,
      dedup_across_levels: row.dedup_across_levels !== undefined ? row.dedup_across_levels : true,
      allow_pow: base.allow_pow !== undefined ? base.allow_pow : true,
      allow_fact: base.allow_fact !== undefined ? base.allow_fact : true,
      allow_sqrt: base.allow_sqrt !== undefined ? base.allow_sqrt : true,
      allow_concat: base.allow_concat !== undefined ? base.allow_concat : true,
      allow_frac_exp: base.allow_frac_exp !== undefined ? base.allow_frac_exp : true,
      allow_unary_minus: base.allow_unary_minus !== undefined ? base.allow_unary_minus : false,
      ascii_ops: base.ascii_ops !== undefined ? base.ascii_ops : false,
      max_val: base.max_val || 10000000,
      max_den: base.max_den || 5040,
      max_fact: base.max_fact || 10,
      dp_level: base.dp_level || 4,
      timeout: base.timeout,
      max_solutions: 200,
    };

    try {
      ensureWorker().postMessage({
        type: "solveAll",
        requestId: state.allRequestId,
        rowId,
        payload,
      });
    } catch (err) {
      entry.loading = false;
      entry.error = "无法启动全部解搜索：" + (err && err.message ? err.message : String(err));
      state.activeAllRowId = null;
      updateAllDrawer(rowId);
      updateRowAllButton(rowId);
    }
  }

  function handleWorkerMessage(event) {
    const msg = event.data;
    if (!msg) return;

    // Messages for solveAll
    if (msg.type === "allBatch" || msg.type === "allDone" || msg.type === "allError") {
      if (msg.requestId !== state.allRequestId) return;
      const entry = state.allSolMap.get(msg.rowId);
      if (!entry) return;

      if (msg.type === "allBatch") {
        for (const expr of msg.items) {
          entry.items.push(expr);
        }
        entry.totalMs = msg.elapsedMs;
        updateAllDrawer(msg.rowId);
        return;
      }

      if (msg.type === "allDone") {
        entry.loading = false;
        entry.done = true;
        entry.totalMs = msg.totalMs;
        entry.truncated = Boolean(msg.truncated);
        entry.timedOut = Boolean(msg.timedOut);
        if (state.activeAllRowId === msg.rowId) {
          state.activeAllRowId = null;
        }
        updateAllDrawer(msg.rowId);
        updateRowAllButton(msg.rowId);
        return;
      }

      if (msg.type === "allError") {
        entry.loading = false;
        entry.error = msg.error;
        if (state.activeAllRowId === msg.rowId) {
          state.activeAllRowId = null;
        }
        updateAllDrawer(msg.rowId);
        updateRowAllButton(msg.rowId);
        return;
      }
    }

    // Messages for main solve
    if (msg.requestId !== state.requestId) return;

    if (msg.type === "error") {
      state.running = false;
      syncRunButtons();
      showError(msg.error);
      return;
    }

    if (msg.type === "start") {
      state.totalCount = msg.totalCount;
      state.ops = msg.ops;
      state.results = [];
      state.rowById.clear();
      state.allSolMap.clear();
      state.solvedCount = 0;
      state.totalMs = 0;
      emptyStage.hidden = true;
      errorBox.hidden = true;
      resultContent.hidden = false;
      resultTableWrap.innerHTML = `<div class="empty-filter">正在计算…</div>`;
      renderSummary();
      return;
    }

    if (msg.type === "batch") {
      const wasEmpty = state.results.length === 0;
      for (const item of msg.items) {
        const idx = state.results.length;
        item._rowId = rowIdFor(item, idx);
        state.results.push(item);
        state.rowById.set(item._rowId, item);
      }
      state.solvedCount = msg.solvedCount;
      state.totalCount = msg.totalCount;
      state.totalMs = msg.elapsedMs;
      renderSummary();
      if (wasEmpty) {
        renderFullTable();
      } else {
        appendBatchToTable(msg.items);
      }
      return;
    }

    if (msg.type === "done") {
      state.running = false;
      state.solvedCount = msg.solvedCount;
      state.totalCount = msg.totalCount;
      state.totalMs = msg.totalMs;
      state.ops = msg.ops;
      syncRunButtons();
      renderSummary();
      if (state.results.length === 0) {
        renderFullTable();
      }
    }
  }

  function stopSolve() {
    if (!state.running) return;
    state.requestId += 1;
    state.running = false;
    state.stopped = true;
    resetWorker();
    syncRunButtons();
    if (state.results.length > 0) {
      renderSummary();
    } else {
      showError("已停止搜索。");
    }
  }

  function runSolve() {
    if (state.running) return;
    if (state.activeAllRowId) {
      stopAllSearch();
    }

    if (!state.allSingle && state.selectedDigits.size === 0) {
      showError("请先在上方选择至少一个数字（0–9），或启用「逐个 1–9」。");
      return;
    }

    const rawTarget = targetInput.value.trim();
    if (!rawTarget) {
      showError("请输入目标数字或范围（如 100、2025、0..100 或 1,5,10..20）。");
      return;
    }

    state.requestId += 1;
    state.running = true;
    state.stopped = false;
    state.filter = "all";
    syncRunButtons();

    const payload = {
      target: rawTarget,
      all_single_digits: state.allSingle,
      digits: state.allSingle ? null : Array.from(state.selectedDigits).sort((a, b) => a - b),
      exact_n: state.mode === "exact" ? parseInt(exactNInput.value, 10) : null,
      max_n: parseInt(maxNInput.value, 10) || 12,
      allow_pow: document.querySelector("#opt-pow").checked,
      allow_fact: document.querySelector("#opt-fact").checked,
      allow_sqrt: document.querySelector("#opt-sqrt").checked,
      allow_concat: document.querySelector("#opt-concat").checked,
      allow_frac_exp: document.querySelector("#opt-frac-exp").checked,
      allow_unary_minus: document.querySelector("#opt-unary-minus").checked,
      ascii_ops: document.querySelector("#opt-ascii").checked,
      max_val: parseInt(document.querySelector("#opt-max-val").value, 10) || 10000000,
      max_den: parseInt(document.querySelector("#opt-max-den").value, 10) || 5040,
      max_fact: parseInt(document.querySelector("#opt-max-fact").value, 10) || 10,
      dp_level: parseInt(document.querySelector("#opt-dp-level").value, 10) || 4,
      timeout: parseFloat(document.querySelector("#opt-timeout").value),
    };
    state.lastPayload = payload;

    try {
      ensureWorker().postMessage({
        type: "solve",
        requestId: state.requestId,
        payload,
      });
    } catch (err) {
      state.running = false;
      syncRunButtons();
      showError("无法启动求解 Worker：" + (err && err.message ? err.message : String(err)));
    }
  }

  async function copyText(text) {
    if (navigator.clipboard && typeof navigator.clipboard.writeText === "function") {
      await navigator.clipboard.writeText(text);
      return;
    }
    const ta = document.createElement("textarea");
    ta.value = text;
    ta.style.position = "fixed";
    ta.style.opacity = "0";
    document.body.append(ta);
    ta.select();
    const ok = document.execCommand("copy");
    ta.remove();
    if (!ok) throw new Error("copy failed");
  }

  // Event bindings
  for (const cb of toggleCheckboxes) {
    syncToggleUI(cb);
    cb.addEventListener("change", () => syncToggleUI(cb));
  }

  for (const tab of modeTabs) {
    tab.addEventListener("click", () => setMode(tab.dataset.mode));
    tab.addEventListener("keydown", (event) => {
      if (event.key !== "ArrowLeft" && event.key !== "ArrowRight") return;
      event.preventDefault();
      const idx = modeTabs.indexOf(tab);
      const dir = event.key === "ArrowRight" ? 1 : -1;
      const next = modeTabs[(idx + dir + modeTabs.length) % modeTabs.length];
      setMode(next.dataset.mode);
      next.focus();
    });
  }

  allSingleBtn.addEventListener("click", () => {
    state.allSingle = !state.allSingle;
    syncDigitUI();
  });

  clearDigitsBtn.addEventListener("click", () => {
    state.allSingle = false;
    state.selectedDigits.clear();
    syncDigitUI();
  });

  digitPills.addEventListener("click", (event) => {
    const btn = event.target.closest("button[data-digit]");
    if (!btn) return;
    const d = Number(btn.dataset.digit);
    if (state.allSingle) {
      state.allSingle = false;
      state.selectedDigits.clear();
      state.selectedDigits.add(d);
    } else if (state.selectedDigits.has(d)) {
      state.selectedDigits.delete(d);
    } else {
      state.selectedDigits.add(d);
    }
    syncDigitUI();
  });

  targetInput.addEventListener("input", syncClearTarget);
  targetInput.addEventListener("keydown", (event) => {
    if (event.key === "Enter") {
      event.preventDefault();
      if (state.running) stopSolve();
      else runSolve();
    }
  });

  clearTargetBtn.addEventListener("click", () => {
    targetInput.value = "";
    syncClearTarget();
    targetInput.focus();
  });

  solveBtn.addEventListener("click", runSolve);
  stopBtn.addEventListener("click", stopSolve);

  filterBtns.addEventListener("click", (event) => {
    const btn = event.target.closest("button[data-f]");
    if (!btn) return;
    state.filter = btn.dataset.f;
    renderSummary();
    renderFullTable();
  });

  resultTableWrap.addEventListener("click", async (event) => {
    const allBtn = event.target.closest(".all-btn[data-all-row]");
    if (allBtn) {
      requestAllSolutions(allBtn.dataset.allRow);
      return;
    }

    const stopAllBtn = event.target.closest("[data-stop-all]");
    if (stopAllBtn) {
      stopAllSearch();
      return;
    }

    const closeAllBtn = event.target.closest("[data-close-all]");
    if (closeAllBtn) {
      const rowId = closeAllBtn.dataset.closeAll;
      const entry = state.allSolMap.get(rowId);
      if (entry) {
        entry.open = false;
        updateAllDrawer(rowId);
        updateRowAllButton(rowId);
      }
      return;
    }

    const copyBtn = event.target.closest(".copy-btn");
    if (!copyBtn) return;
    const text = copyBtn.dataset.copy;
    try {
      await copyText(text);
      copyBtn.textContent = "已复制";
      copyBtn.classList.add("is-copied");
      setTimeout(() => {
        copyBtn.textContent = "复制";
        copyBtn.classList.remove("is-copied");
      }, 1200);
    } catch {
      copyBtn.textContent = "失败";
      setTimeout(() => {
        copyBtn.textContent = "复制";
      }, 1200);
    }
  });

  syncDigitUI();
  syncClearTarget();
  syncRunButtons();
})();
