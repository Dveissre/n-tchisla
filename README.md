# n-Tchisla

n-Tchisla 求解器的纯前端版本：用指定的 1–10 种数字（可重复、可拼接，多位数不以 0 开头）与算术运算凑出目标整数。

支持最少位数与精确位数两种模式、区间批量查询、运算符号开关（`^`、`!`、`√`、拼接、有理数指数、一元负号），以及针对已求得 `k` 查询全部等价去重解。计算在 Web Worker 中运行。

## 本地预览

Web Worker 需要通过 HTTP 访问：

```powershell
py -m http.server 8000
```

打开 `http://127.0.0.1:8000/`。

## 测试

```powershell
node .\test_solver.js
```
