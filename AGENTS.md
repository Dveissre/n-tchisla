# AGENTS.md

## 项目

`n-tchisla` 是纯前端静态 **n-Tchisla** 求解网站，使用原生 HTML / CSS / JavaScript 与 Web Worker。

- 线上部署目标：GitHub Pages。
- 入口：`index.html`。
- 无框架、无打包、无运行时依赖。
- 除用户明确要求外，不提交、不推送。

## 文件职责

| 路径 | 职责 |
| --- | --- |
| `index.html` | 页面结构、模式切换、数字集合与运算开关、高级选项、结果区 |
| `styles.css` | 样式（纯白底、方角、中文衬线与 `lining-nums tabular-nums`、移动端无水平溢出） |
| `solver.js` | 纯 JS n-Tchisla 求解引擎（兼容 Web Worker / 浏览器 / Node.js） |
| `worker.js` | Web Worker 包装层、LRU `SolverCache`、流式分批回传与参数校验 |
| `app.js` | 主线程交互、Worker 生命周期、停止/重建、筛选与复制 |
| `test_solver.js` | Node.js 单元测试与耗时基准 |
| `.github/workflows/static.yml` | GitHub Pages 静态部署工作流 |

## 验证

```powershell
Set-Location C:\Projects\Web\n-tchisla
node --check .\solver.js
node --check .\worker.js
node --check .\app.js
node --check .\test_solver.js
node .\test_solver.js
```

本地预览（需 HTTP 服务以加载 Web Worker）：

```powershell
Set-Location C:\Projects\Web\n-tchisla
py -m http.server 8000
```
