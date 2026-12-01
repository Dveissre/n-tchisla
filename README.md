# n-Tchisla

纯前端静态 **n-Tchisla** 求解器（原生 HTML / CSS / JavaScript + Web Worker，零框架、零打包、零外部运行时依赖），可直接部署至 GitHub Pages。

## 功能

- **任意 1–10 种数字集合**：支持自由多选 `0–9`（可重复使用与自由拼接，禁止多位数前导 `0`），并支持「逐个遍历 1–9（1-Tchisla）」快捷模式。
- **双模式与批量查询**：支持「最少位数」与「精确位数 k」（位数上限 30），支持单值、逗号列表与区间语法（如 `100`、`2025`、`0..100`、`1,5,10..20`）。
- **独立运算开关**：基础 `+ − × ÷` 常开；可开关幂次 `^`、阶乘 `!`、平方根 `√`、多位数拼接，以及高级选项中的有理数指数、一元负号、`ASCII sqrt()`、`max_val`、`max_den`、`max_fact`、`dp_level`、单条超时时间。
- **纯 JS 高性能引擎**：DP 表分离 `ints[k]` 与 `fracs[k]`、打包分数键、紧凑回溯节点、常规热路径原生 `Number` + 超大整数与精确回代验证 `BigInt`、`!` / `√` BFS 一元闭包、`√(a^b)` / `√(√(a^b))` 越界捷径、`a^(u-v)` 负指数、规模自适应 DP、递归双向逆推（Meet-in-the-Middle）与 `O(k)` 拼接直判。
- **Web Worker + 流式回传**：求解运行于独立 `worker.js`（内置 LRU `SolverCache`），支持流式批次进度更新与「停止」按钮（立即终止并重建 Worker）。

## 本地预览

Web Worker 需通过 HTTP 访问（不可直接双击 `index.html`）：

```powershell
Set-Location C:\Projects\Web\n-tchisla
py -m http.server 8000
```

在浏览器打开 `http://127.0.0.1:8000/`。

## 测试与基准

```powershell
Set-Location C:\Projects\Web\n-tchisla
node --check .\solver.js
node --check .\worker.js
node --check .\app.js
node --check .\test_solver.js
node .\test_solver.js
```

## GitHub Pages 部署

仓库根目录包含 `.github/workflows/static.yml`。推送至 GitHub 仓库的 `main` 分支，并在仓库 Settings -> Pages 中将 Source 设为 **GitHub Actions** 即可自动部署。
