/**
 * Pure JavaScript n-Tchisla solver.
 *
 * Faithful high-performance port of the Python n-Tchisla engine:
 * - Separate DP tables for ints[k] and fracs[k] with packed integer fraction keys
 *   and compact backtracking nodes (zero string formatting during search).
 * - Native Number fast path in DP and safe-integer ranges, with automatic BigInt
 *   fallback for large integers (e.g. 4^24, 20!, 16+ digit targets) and exact
 *   arbitrary-precision verification.
 * - Full unary BFS closure over ! and √, √(a^b) / √(√(a^b)) out-of-bounds shortcuts,
 *   a^(u - v) negative-exponent handling without unary minus, size-aware adaptive DP,
 *   recursive meet-in-the-middle inverse search, and O(k) direct concatenation check.
 */
(function (root, factory) {
  if (typeof module === "object" && module.exports) {
    module.exports = factory();
  } else {
    root.NTchislaSolver = factory();
  }
})(typeof self !== "undefined" ? self : globalThis, function () {
  "use strict";

  const MAX_SAFE = Number.MAX_SAFE_INTEGER; // 9007199254740991 (2^53 - 1)
  const MAX_SAFE_BIG = 9007199254740991n;
  const SAFE_MUL_SQRT = 94906265; // floor(sqrt(MAX_SAFE))

  function nowMs() {
    if (typeof performance !== "undefined" && typeof performance.now === "function") {
      return performance.now();
    }
    return Date.now();
  }

  class SearchTimeout extends Error {
    constructor(message) {
      super(message || "Search timeout");
      this.name = "SearchTimeout";
    }
  }

  // ------------------------------------------------------------------
  // Exact integer & rational helpers (Number fast path + BigInt fallback)
  // ------------------------------------------------------------------

  function normInt(x) {
    if (typeof x === "number") {
      return x;
    }
    if (x >= -MAX_SAFE_BIG && x <= MAX_SAFE_BIG) {
      return Number(x);
    }
    return x;
  }

  function normNonNegInt(x) {
    if (typeof x === "number") {
      return x;
    }
    if (x <= MAX_SAFE_BIG) {
      return Number(x);
    }
    return x;
  }

  function isIntVal(v) {
    return typeof v === "number" || typeof v === "bigint";
  }

  function valIsZero(v) {
    return v === 0 || v === 0n;
  }

  function valIsOne(v) {
    return v === 1 || v === 1n;
  }

  function valEq(a, b) {
    if (a === b) return true;
    if (Array.isArray(a) && Array.isArray(b)) {
      return a[0] === b[0] && a[1] === b[1];
    }
    return false;
  }

  function valKey(v) {
    if (typeof v === "number") return v;
    if (typeof v === "bigint") return v.toString();
    return v[0] + "/" + v[1];
  }

  function bitLengthNum(n) {
    if (n <= 0) return 0;
    if (n <= 0xffffffff) return 32 - Math.clz32(n);
    const hi = Math.floor(n / 4294967296);
    return 32 + (32 - Math.clz32(hi));
  }

  function bitLengthBig(n) {
    if (n <= 0n) return 0;
    const hex = n.toString(16);
    const lead = parseInt(hex[0], 16);
    return (hex.length - 1) * 4 + (32 - Math.clz32(lead));
  }

  function intBitLength(n) {
    return typeof n === "number" ? bitLengthNum(n) : bitLengthBig(n);
  }

  function gcdNum(a, b) {
    while (b !== 0) {
      const t = a % b;
      a = b;
      b = t;
    }
    return a;
  }

  function gcdBig(a, b) {
    if (a < 0n) a = -a;
    if (b < 0n) b = -b;
    while (b !== 0n) {
      const t = a % b;
      a = b;
      b = t;
    }
    return a;
  }

  function intGcd(a, b) {
    if (typeof a === "number" && typeof b === "number") {
      return gcdNum(a, b);
    }
    return normNonNegInt(gcdBig(BigInt(a), BigInt(b)));
  }

  function isqrtNum(n) {
    if (n < 0) return -1;
    if (n < 2) return n;
    let r = Math.floor(Math.sqrt(n));
    while ((r + 1) * (r + 1) <= n) r += 1;
    while (r * r > n) r -= 1;
    return r;
  }

  function isqrtBig(n) {
    if (n < 0n) return -1n;
    if (n < 2n) return n;
    if (n <= MAX_SAFE_BIG) return BigInt(isqrtNum(Number(n)));
    let x = 1n << BigInt((bitLengthBig(n) + 1) >> 1);
    while (true) {
      const y = (x + n / x) >> 1n;
      if (y >= x) return x;
      x = y;
    }
  }

  function powBigInt(base, exp) {
    let b = typeof base === "bigint" ? base : BigInt(base);
    let e = typeof exp === "bigint" ? exp : BigInt(exp);
    let res = 1n;
    while (e > 0n) {
      if ((e & 1n) === 1n) res *= b;
      e >>= 1n;
      if (e > 0n) b *= b;
    }
    return res;
  }

  function exactIrootNum(n, k) {
    if (n < 0) return -1;
    if (n <= 1 || k === 1) return n;
    if (k === 2) {
      const r = isqrtNum(n);
      return r * r === n ? r : -1;
    }
    if (bitLengthNum(n) - 1 < k) return -1;
    let r = Math.round(Math.pow(n, 1 / k));
    if (r < 1) r = 1;
    const bn = BigInt(n);
    const bk = BigInt(k);
    const p = powBigInt(BigInt(r), bk);
    if (p === bn) return r;
    if (p < bn) {
      r += 1;
      return powBigInt(BigInt(r), bk) === bn ? r : -1;
    }
    r -= 1;
    return r >= 0 && powBigInt(BigInt(r), bk) === bn ? r : -1;
  }

  function exactIrootBig(n, k) {
    if (n < 0n) return -1n;
    if (n <= 1n || k === 1) return n;
    if (k === 2) {
      const r = isqrtBig(n);
      return r * r === n ? r : -1n;
    }
    const bl = bitLengthBig(n);
    if (bl - 1 < k) return -1n;
    if (n <= MAX_SAFE_BIG) {
      return BigInt(exactIrootNum(Number(n), k));
    }
    const bk = BigInt(k);
    let lo = 1n << BigInt(Math.floor((bl - 1) / k));
    let hi = 1n << BigInt(Math.floor((bl + k - 1) / k));
    while (lo <= hi) {
      const mid = (lo + hi) >> 1n;
      const p = powBigInt(mid, bk);
      if (p === n) return mid;
      if (p < n) {
        lo = mid + 1n;
      } else {
        hi = mid - 1n;
      }
    }
    return -1n;
  }

  function exactIroot(n, k) {
    if (typeof n === "number") {
      return exactIrootNum(n, k);
    }
    const r = exactIrootBig(n, k);
    return r < 0n ? -1 : normNonNegInt(r);
  }

  function intAdd(a, b) {
    if (typeof a === "number" && typeof b === "number") {
      const s = a + b;
      if (s <= MAX_SAFE) return s;
      return BigInt(a) + BigInt(b);
    }
    return normNonNegInt(BigInt(a) + BigInt(b));
  }

  function intSub(a, b) {
    if (typeof a === "number" && typeof b === "number") {
      return a - b;
    }
    return normNonNegInt(BigInt(a) - BigInt(b));
  }

  function intMul(a, b) {
    if (a === 0 || b === 0 || a === 0n || b === 0n) return 0;
    if (typeof a === "number" && typeof b === "number") {
      if (a <= SAFE_MUL_SQRT && b <= SAFE_MUL_SQRT) return a * b;
      const p = a * b;
      if (p <= MAX_SAFE) return p;
      return BigInt(a) * BigInt(b);
    }
    return normNonNegInt(BigInt(a) * BigInt(b));
  }

  function intDivFloor(a, b) {
    if (typeof a === "number" && typeof b === "number") {
      return Math.floor(a / b);
    }
    return normNonNegInt(BigInt(a) / BigInt(b));
  }

  function intMod(a, b) {
    if (typeof a === "number" && typeof b === "number") {
      return a % b;
    }
    return normNonNegInt(BigInt(a) % BigInt(b));
  }

  function intCmp(a, b) {
    if (typeof a === "number" && typeof b === "number") {
      return a < b ? -1 : a > b ? 1 : 0;
    }
    const ba = BigInt(a);
    const bb = BigInt(b);
    return ba < bb ? -1 : ba > bb ? 1 : 0;
  }

  function intLog(v) {
    if (typeof v === "number") return Math.log(v);
    const bl = bitLengthBig(v);
    if (bl <= 53) return Math.log(Number(v));
    const shift = bl - 53;
    return Math.log(Number(v >> BigInt(shift))) + shift * Math.LN2;
  }

  function valLog(v) {
    if (isIntVal(v)) return intLog(v);
    return intLog(v[0]) - intLog(v[1]);
  }

  function makeVal(num, den) {
    if (valIsZero(num)) return 0;
    if (valIsOne(den)) return normNonNegInt(num);
    const g = intGcd(num, den);
    const rn = intDivFloor(num, g);
    const rd = intDivFloor(den, g);
    return valIsOne(rd) ? rn : [rn, rd];
  }

  function valAdd(a, b) {
    if (isIntVal(a)) {
      if (isIntVal(b)) return intAdd(a, b);
      const bn = b[0];
      const bd = b[1];
      return [intAdd(intMul(a, bd), bn), bd];
    }
    const an = a[0];
    const ad = a[1];
    if (isIntVal(b)) {
      return [intAdd(an, intMul(b, ad)), ad];
    }
    const bn = b[0];
    const bd = b[1];
    return makeVal(intAdd(intMul(an, bd), intMul(bn, ad)), intMul(ad, bd));
  }

  function valSubAbs(a, b) {
    if (isIntVal(a)) {
      if (isIntVal(b)) {
        if (intCmp(a, b) >= 0) return [intSub(a, b), true];
        return [intSub(b, a), false];
      }
      const bn = b[0];
      const bd = b[1];
      const abd = intMul(a, bd);
      const c = intCmp(abd, bn);
      if (c === 0) return [0, true];
      if (c > 0) return [[intSub(abd, bn), bd], true];
      return [[intSub(bn, abd), bd], false];
    }
    const an = a[0];
    const ad = a[1];
    if (isIntVal(b)) {
      const bad = intMul(b, ad);
      const c = intCmp(an, bad);
      if (c === 0) return [0, true];
      if (c > 0) return [[intSub(an, bad), ad], true];
      return [[intSub(bad, an), ad], false];
    }
    const bn = b[0];
    const bd = b[1];
    const lhs = intMul(an, bd);
    const rhs = intMul(bn, ad);
    const c = intCmp(lhs, rhs);
    if (c === 0) return [0, true];
    const denom = intMul(ad, bd);
    if (c > 0) return [makeVal(intSub(lhs, rhs), denom), true];
    return [makeVal(intSub(rhs, lhs), denom), false];
  }

  function valMul(a, b) {
    if (valIsZero(a) || valIsZero(b)) return 0;
    if (isIntVal(a)) {
      if (isIntVal(b)) return intMul(a, b);
      const bn = b[0];
      const bd = b[1];
      const g = intGcd(a, bd);
      if (g === bd) return intMul(intDivFloor(a, bd), bn);
      return [intMul(intDivFloor(a, g), bn), intDivFloor(bd, g)];
    }
    const an = a[0];
    const ad = a[1];
    if (isIntVal(b)) {
      const g = intGcd(b, ad);
      if (g === ad) return intMul(an, intDivFloor(b, ad));
      return [intMul(an, intDivFloor(b, g)), intDivFloor(ad, g)];
    }
    const bn = b[0];
    const bd = b[1];
    const g1 = intGcd(an, bd);
    const g2 = intGcd(bn, ad);
    const num = intMul(intDivFloor(an, g1), intDivFloor(bn, g2));
    const den = intMul(intDivFloor(ad, g2), intDivFloor(bd, g1));
    return valIsOne(den) ? num : [num, den];
  }

  function valDiv(a, b) {
    if (valIsZero(b)) return null;
    if (valIsZero(a)) return 0;
    if (isIntVal(a)) {
      if (isIntVal(b)) {
        if (valIsZero(intMod(a, b))) return intDivFloor(a, b);
        const g = intGcd(a, b);
        return [intDivFloor(a, g), intDivFloor(b, g)];
      }
      const bn = b[0];
      const bd = b[1];
      const g = intGcd(a, bn);
      if (g === bn) return intMul(intDivFloor(a, bn), bd);
      return [intMul(intDivFloor(a, g), bd), intDivFloor(bn, g)];
    }
    const an = a[0];
    const ad = a[1];
    if (isIntVal(b)) {
      const g = intGcd(an, b);
      return [intDivFloor(an, g), intMul(ad, intDivFloor(b, g))];
    }
    const bn = b[0];
    const bd = b[1];
    const g1 = intGcd(an, bn);
    const g2 = intGcd(bd, ad);
    const num = intMul(intDivFloor(an, g1), intDivFloor(bd, g2));
    const den = intMul(intDivFloor(ad, g2), intDivFloor(bn, g1));
    return valIsOne(den) ? num : [num, den];
  }

  function valPowExact(a, b, maxNum, maxDen, negExp, allowFracExp) {
    if (valIsZero(b)) return valIsZero(a) ? null : 1;
    if (valIsZero(a)) return negExp ? null : 0;
    if (valIsOne(a)) return 1;

    let an = isIntVal(a) ? a : a[0];
    let ad = isIntVal(a) ? 1 : a[1];
    if (negExp) {
      const tmp = an;
      an = ad;
      ad = tmp;
    }

    let bn, bd;
    if (isIntVal(b)) {
      bn = b;
      bd = 1;
    } else {
      if (!allowFracExp) return null;
      bn = b[0];
      bd = b[1];
    }

    if (intCmp(bd, 1) > 0) {
      if (typeof bd === "bigint") {
        // An integer >= 2 has at least 2^(bd) bits, far larger than any practical limit
        if (intCmp(an, 1) > 0 || intCmp(ad, 1) > 0) return null;
      }
      const bdNum = Number(bd);
      if (intCmp(an, 1) > 0) {
        if (intBitLength(an) - 1 < bdNum) return null;
        const rn = exactIroot(an, bdNum);
        if (rn < 0) return null;
        an = rn;
      }
      if (intCmp(ad, 1) > 0) {
        if (intBitLength(ad) - 1 < bdNum) return null;
        const rd = exactIroot(ad, bdNum);
        if (rd < 0) return null;
        ad = rd;
      }
    }

    if (valIsOne(bn)) {
      if (intCmp(an, maxNum) <= 0 && intCmp(ad, maxDen) <= 0) {
        return valIsOne(ad) ? normNonNegInt(an) : [normNonNegInt(an), normNonNegInt(ad)];
      }
      return null;
    }

    const maxNumBits = intBitLength(maxNum);
    const maxDenBits = intBitLength(maxDen);
    if (typeof bn === "bigint") {
      if (intCmp(an, 1) > 0 || intCmp(ad, 1) > 0) return null;
    }
    const bnNum = Number(bn);
    if (intCmp(an, 1) > 0 && (intBitLength(an) - 1) * bnNum > maxNumBits) return null;
    if (intCmp(ad, 1) > 0 && (intBitLength(ad) - 1) * bnNum > maxDenBits) return null;

    const maxNumBig = BigInt(maxNum);
    const maxDenBig = BigInt(maxDen);
    const rnBig = powBigInt(BigInt(an), BigInt(bnNum));
    if (rnBig > maxNumBig) return null;
    const rdBig = powBigInt(BigInt(ad), BigInt(bnNum));
    if (rdBig > maxDenBig) return null;

    const rn = normNonNegInt(rnBig);
    const rd = normNonNegInt(rdBig);
    return valIsOne(rd) ? rn : [rn, rd];
  }

  function limitDenominator(r, maxDen) {
    if (!Number.isFinite(r) || r <= 0 || maxDen < 1) return null;
    let p0 = 0;
    let q0 = 1;
    let p1 = 1;
    let q1 = 0;
    let x = r;
    for (let iter = 0; iter < 64; iter++) {
      const a = Math.floor(x);
      const q2 = q0 + a * q1;
      if (q2 > maxDen) {
        const k = Math.floor((maxDen - q0) / q1);
        const bp = p0 + k * p1;
        const bq = q0 + k * q1;
        if (bq > 0 && Math.abs(r - bp / bq) < Math.abs(r - p1 / q1)) {
          return [bp, bq];
        }
        return [p1, q1];
      }
      const p2 = p0 + a * p1;
      p0 = p1;
      q0 = q1;
      p1 = p2;
      q1 = q2;
      const rem = x - a;
      if (rem <= 1e-12) {
        return [p1, q1];
      }
      x = 1 / rem;
    }
    return [p1, q1];
  }

  // ------------------------------------------------------------------
  // Exact BigInt rational arithmetic (used for ExprTree.evaluate)
  // ------------------------------------------------------------------

  function ratMake(num, den) {
    if (den === 0n) throw new Error("Division by zero");
    if (num === 0n) return { num: 0n, den: 1n };
    if (den < 0n) {
      num = -num;
      den = -den;
    }
    const g = gcdBig(num < 0n ? -num : num, den);
    return { num: num / g, den: den / g };
  }

  function factorialBig(n) {
    if (n < 0n || n > 10000n) {
      throw new Error("Invalid factorial argument: " + n.toString());
    }
    let res = 1n;
    for (let i = 2n; i <= n; i += 1n) {
      res *= i;
    }
    return res;
  }

  // ------------------------------------------------------------------
  // Parsing & formatting helpers
  // ------------------------------------------------------------------

  function normalizeDigits(digits) {
    const set = new Set();
    for (const raw of digits) {
      const d = typeof raw === "number" ? raw : Number(raw);
      if (!Number.isInteger(d) || d < 0 || d > 9) {
        throw new Error("digits must be a non-empty collection of integers in 0..9");
      }
      set.add(d);
    }
    if (set.size === 0) {
      throw new Error("digits must be a non-empty collection of integers in 0..9");
    }
    return Array.from(set).sort((a, b) => a - b);
  }

  function parseDigits(spec) {
    const cleaned = String(spec).trim();
    if (!cleaned) {
      throw new Error("empty digit specification");
    }
    const out = [];
    for (let i = 0; i < cleaned.length; i++) {
      const ch = cleaned[i];
      if (ch >= "0" && ch <= "9") {
        out.push(ch.charCodeAt(0) - 48);
      } else if (",; {}[]()".indexOf(ch) !== -1) {
        continue;
      } else {
        throw new Error("invalid character '" + ch + "' in digit specification '" + spec + "'");
      }
    }
    return normalizeDigits(out);
  }

  function formatDigitsLabel(digits) {
    if (digits.length === 1) return String(digits[0]);
    return "{" + digits.join(",") + "}";
  }

  function parseStrictInt(token) {
    const s = token.trim();
    if (!/^[+-]?\d+$/.test(s)) {
      throw new Error("Invalid integer: " + token);
    }
    return normInt(BigInt(s));
  }

  function parseRange(spec, maxItems) {
    const out = [];
    const parts = String(spec).split(",");
    for (const rawPart of parts) {
      const part = rawPart.trim();
      if (!part) continue;
      let sep = null;
      if (part.indexOf("..") !== -1) sep = "..";
      else if (part.indexOf(":") !== -1) sep = ":";

      if (sep !== null) {
        const idx = part.indexOf(sep);
        const aStr = part.slice(0, idx).trim();
        const bStr = part.slice(idx + sep.length).trim();
        if (!/^[+-]?\d+$/.test(aStr) || !/^[+-]?\d+$/.test(bStr)) {
          throw new Error("Invalid range: " + part);
        }
        const a = BigInt(aStr);
        const b = BigInt(bStr);
        if (b >= a) {
          const count = b - a + 1n;
          if (maxItems != null && BigInt(out.length) + count > BigInt(maxItems)) {
            throw new Error("Range too large: " + count.toString() + " items (limit " + maxItems + ")");
          }
          for (let cur = a; cur <= b; cur += 1n) {
            out.push(normInt(cur));
          }
        }
      } else {
        out.push(parseStrictInt(part));
        if (maxItems != null && out.length > maxItems) {
          throw new Error("Too many targets (limit " + maxItems + ")");
        }
      }
    }
    return out;
  }

  // ------------------------------------------------------------------
  // SolverConfig
  // ------------------------------------------------------------------

  class SolverConfig {
    constructor(opts) {
      const o = opts || {};
      const rawDigits = o.digits !== undefined ? o.digits : o.digit;
      if (typeof rawDigits === "number") {
        this.digits = normalizeDigits([rawDigits]);
      } else {
        this.digits = normalizeDigits(rawDigits);
      }

      const pick = (camel, snake, def) => {
        if (o[camel] !== undefined) return o[camel];
        if (o[snake] !== undefined) return o[snake];
        return def;
      };

      this.allowPow = Boolean(pick("allowPow", "allow_pow", true));
      this.allowFact = Boolean(pick("allowFact", "allow_fact", true));
      this.allowSqrt = Boolean(pick("allowSqrt", "allow_sqrt", true));
      this.allowConcat = Boolean(pick("allowConcat", "allow_concat", true));
      this.allowFracExp = Boolean(pick("allowFracExp", "allow_frac_exp", true));
      this.allowUnaryMinus = Boolean(pick("allowUnaryMinus", "allow_unary_minus", false));
      this.maxVal = Math.floor(Number(pick("maxVal", "max_val", 10000000)));
      this.maxDen = Math.floor(Number(pick("maxDen", "max_den", 5040)));
      this.maxFact = Math.floor(Number(pick("maxFact", "max_fact", 10)));
      this.maxDpLevel = Math.floor(Number(pick("maxDpLevel", "max_dp_level", 4)));
      this.dpBuildLimit = Math.floor(Number(pick("dpBuildLimit", "dp_build_limit", 1500)));
      this.adaptiveDpThreshold = Math.floor(Number(pick("adaptiveDpThreshold", "adaptive_dp_threshold", 1200)));
      this.maxDpStatesHard = Math.floor(Number(pick("maxDpStatesHard", "max_dp_states_hard", 12000)));
      this.dedupAcrossLevels = Boolean(pick("dedupAcrossLevels", "dedup_across_levels", true));
      this.asciiOps = Boolean(pick("asciiOps", "ascii_ops", false));
    }

    cacheKey() {
      return [
        this.digits.join(","),
        this.allowPow ? 1 : 0,
        this.allowFact ? 1 : 0,
        this.allowSqrt ? 1 : 0,
        this.allowConcat ? 1 : 0,
        this.allowFracExp ? 1 : 0,
        this.allowUnaryMinus ? 1 : 0,
        this.maxVal,
        this.maxDen,
        this.maxFact,
        this.maxDpLevel,
        this.dpBuildLimit,
        this.adaptiveDpThreshold,
        this.maxDpStatesHard,
        this.dedupAcrossLevels ? 1 : 0,
      ].join("|");
    }
  }

  // ------------------------------------------------------------------
  // ExprTree
  // ------------------------------------------------------------------

  class ExprTree {
    constructor(kind, opts) {
      const o = opts || {};
      this.kind = kind; // 'C', '!', 'S', 'NEG', '+', '-', '*', '/', '^'
      this.value = o.value !== undefined ? o.value : null;
      this.left = o.left !== undefined ? o.left : null;
      this.right = o.right !== undefined ? o.right : null;
      this.digitCount = o.digitCount !== undefined ? o.digitCount : 0;
    }

    canNegateWithoutUnary() {
      const k = this.kind;
      if (k === "-") return true;
      if (k === "*" || k === "/") {
        return this.left.canNegateWithoutUnary() || this.right.canNegateWithoutUnary();
      }
      if (k === "+") {
        return this.left.canNegateWithoutUnary() && this.right.canNegateWithoutUnary();
      }
      return false;
    }

    negated(allowUnary) {
      const k = this.kind;
      if (k === "-") {
        return new ExprTree("-", { left: this.right, right: this.left, digitCount: this.digitCount });
      }
      if (k === "*" || k === "/") {
        if (this.left.canNegateWithoutUnary()) {
          return new ExprTree(k, {
            left: this.left.negated(false),
            right: this.right,
            digitCount: this.digitCount,
          });
        }
        if (this.right.canNegateWithoutUnary()) {
          return new ExprTree(k, {
            left: this.left,
            right: this.right.negated(false),
            digitCount: this.digitCount,
          });
        }
      }
      if (k === "+" && this.left.canNegateWithoutUnary() && this.right.canNegateWithoutUnary()) {
        return new ExprTree("+", {
          left: this.left.negated(false),
          right: this.right.negated(false),
          digitCount: this.digitCount,
        });
      }
      if (allowUnary) {
        return new ExprTree("NEG", { left: this, digitCount: this.digitCount });
      }
      return null;
    }

    precedence() {
      const k = this.kind;
      if (k === "+" || k === "-") return 1;
      if (k === "*" || k === "/") return 2;
      if (k === "NEG") return 3;
      if (k === "^") return 4;
      if (k === "!" || k === "S") return 5;
      return 6; // 'C'
    }

    format(asciiOps) {
      const ascii = Boolean(asciiOps);
      const k = this.kind;
      if (k === "C") return String(this.value);
      if (k === "NEG") {
        const inner = this.left.format(ascii);
        return this.left.precedence() < 4 ? "-(" + inner + ")" : "-" + inner;
      }
      if (k === "!") {
        const inner = this.left.format(ascii);
        return this.left.kind !== "C" ? "(" + inner + ")!" : inner + "!";
      }
      if (k === "S") {
        const inner = this.left.format(ascii);
        if (ascii) return "sqrt(" + inner + ")";
        return this.left.kind === "C" ? "√" + inner : "√(" + inner + ")";
      }

      const p = this.precedence();
      const lp = this.left.precedence();
      const rp = this.right.precedence();
      let ls = this.left.format(ascii);
      let rs = this.right.format(ascii);

      if (k === "+") return ls + " + " + rs;
      if (k === "-") {
        if (rp <= p) rs = "(" + rs + ")";
        return ls + " - " + rs;
      }
      if (k === "*") {
        if (lp < p) ls = "(" + ls + ")";
        if (rp < p) rs = "(" + rs + ")";
        return ls + " * " + rs;
      }
      if (k === "/") {
        if (lp < p) ls = "(" + ls + ")";
        if (rp <= p) rs = "(" + rs + ")";
        return ls + " / " + rs;
      }
      if (k === "^") {
        if (this.left.kind !== "C" && this.left.kind !== "!") ls = "(" + ls + ")";
        if (this.right.kind !== "C" && this.right.kind !== "!" && this.right.kind !== "S") {
          rs = "(" + rs + ")";
        }
        return ls + "^" + rs;
      }
      throw new Error("Unknown node kind: " + k);
    }

    evaluate() {
      const k = this.kind;
      if (k === "C") {
        return { num: BigInt(this.value), den: 1n };
      }
      if (k === "NEG") {
        const lv = this.left.evaluate();
        return { num: -lv.num, den: lv.den };
      }
      if (k === "!") {
        const lv = this.left.evaluate();
        if (lv.den !== 1n || lv.num < 0n) {
          throw new Error("Invalid factorial argument: " + lv.num + "/" + lv.den);
        }
        return { num: factorialBig(lv.num), den: 1n };
      }
      if (k === "S") {
        const lv = this.left.evaluate();
        if (lv.num < 0n) {
          throw new Error("Invalid sqrt argument: " + lv.num + "/" + lv.den);
        }
        const rn = exactIrootBig(lv.num, 2);
        const rd = exactIrootBig(lv.den, 2);
        if (rn < 0n || rd < 0n) {
          throw new Error("Irrational sqrt: " + lv.num + "/" + lv.den);
        }
        return ratMake(rn, rd);
      }

      const lv = this.left.evaluate();
      const rv = this.right.evaluate();
      if (k === "+") {
        return ratMake(lv.num * rv.den + rv.num * lv.den, lv.den * rv.den);
      }
      if (k === "-") {
        return ratMake(lv.num * rv.den - rv.num * lv.den, lv.den * rv.den);
      }
      if (k === "*") {
        return ratMake(lv.num * rv.num, lv.den * rv.den);
      }
      if (k === "/") {
        if (rv.num === 0n) throw new Error("Division by zero");
        return ratMake(lv.num * rv.den, lv.den * rv.num);
      }
      if (k === "^") {
        if (rv.num === 0n) {
          if (lv.num === 0n) throw new Error("0^0 indeterminate");
          return { num: 1n, den: 1n };
        }
        let an = lv.num;
        let ad = lv.den;
        let bn = rv.num;
        const bd = rv.den;
        if (bn < 0n) {
          if (an === 0n) throw new Error("Zero to negative power");
          const tmp = an;
          an = ad;
          ad = tmp;
          bn = -bn;
          if (ad < 0n) {
            an = -an;
            ad = -ad;
          }
        }
        if (bd > 1n) {
          if (an < 0n) throw new Error("Negative base with fractional exponent");
          const bdNum = Number(bd);
          const rn = exactIrootBig(an, bdNum);
          const rd = exactIrootBig(ad, bdNum);
          if (rn < 0n || rd < 0n) {
            throw new Error("Irrational power");
          }
          an = rn;
          ad = rd;
        }
        return ratMake(powBigInt(an, bn), powBigInt(ad, bn));
      }
      throw new Error("Unknown node kind: " + k);
    }

    canonicalKey() {
      return canonicalKey(this);
    }
  }

  // ------------------------------------------------------------------
  // Algebraic canonical key for equivalence deduplication
  // ------------------------------------------------------------------

  function isEvenIntExpr(node) {
    if (node.kind === "C") {
      if (typeof node.value === "number") return node.value % 2 === 0;
      return node.value % 2n === 0n;
    }
    if (node.kind === "!" && node.left.kind === "C") {
      return node.left.value >= 2;
    }
    return false;
  }

  function collectAdditive(node, sign, pos, neg) {
    const k = node.kind;
    if (k === "+") {
      collectAdditive(node.left, sign, pos, neg);
      collectAdditive(node.right, sign, pos, neg);
      return;
    }
    if (k === "-") {
      collectAdditive(node.left, sign, pos, neg);
      collectAdditive(node.right, -sign, pos, neg);
      return;
    }
    if (k === "NEG") {
      collectAdditive(node.left, -sign, pos, neg);
      return;
    }
    const term = signedCanon(node);
    const effSign = sign * term.sign;
    if (effSign > 0) pos.push(term.body);
    else neg.push(term.body);
  }

  function collectMultiplicative(node, isDiv, mul, div, state) {
    const k = node.kind;
    if (k === "*") {
      collectMultiplicative(node.left, isDiv, mul, div, state);
      collectMultiplicative(node.right, isDiv, mul, div, state);
      return;
    }
    if (k === "/") {
      collectMultiplicative(node.left, isDiv, mul, div, state);
      collectMultiplicative(node.right, !isDiv, mul, div, state);
      return;
    }
    if (k === "NEG") {
      state.sign = -state.sign;
      collectMultiplicative(node.left, isDiv, mul, div, state);
      return;
    }
    const factor = signedCanon(node);
    if (factor.sign < 0) state.sign = -state.sign;
    if (isDiv) div.push(factor.body);
    else mul.push(factor.body);
  }

  function signedCanon(node) {
    const k = node.kind;
    if (k === "C") {
      return { sign: 1, body: "C(" + node.value + ")" };
    }
    if (k === "NEG") {
      const inner = signedCanon(node.left);
      return { sign: -inner.sign, body: inner.body };
    }
    if (k === "!") {
      return { sign: 1, body: "F(" + exprCanonString(node.left) + ")" };
    }
    if (k === "S") {
      return { sign: 1, body: "S(" + exprCanonString(node.left) + ")" };
    }
    if (k === "+" || k === "-") {
      const pos = [];
      const neg = [];
      collectAdditive(node, 1, pos, neg);
      pos.sort();
      neg.sort();
      if (neg.length === 0) {
        if (pos.length === 1) return { sign: 1, body: pos[0] };
        return { sign: 1, body: "A([" + pos.join(",") + "],[])" };
      }
      if (pos.length === 0) {
        if (neg.length === 1) return { sign: -1, body: neg[0] };
        return { sign: -1, body: "A([" + neg.join(",") + "],[])" };
      }
      const pStr = pos.join(",");
      const nStr = neg.join(",");
      const posGeNeg =
        pos.length > neg.length || (pos.length === neg.length && pStr >= nStr);
      if (posGeNeg) {
        return { sign: 1, body: "A([" + pStr + "],[" + nStr + "])" };
      }
      return { sign: -1, body: "A([" + nStr + "],[" + pStr + "])" };
    }
    if (k === "*" || k === "/") {
      const mul = [];
      const div = [];
      const state = { sign: 1 };
      collectMultiplicative(node, false, mul, div, state);
      mul.sort();
      div.sort();
      if (div.length === 0 && mul.length === 1) {
        return { sign: state.sign, body: mul[0] };
      }
      return {
        sign: state.sign,
        body: "M([" + mul.join(",") + "],[" + div.join(",") + "])",
      };
    }
    if (k === "^") {
      const base = signedCanon(node.left);
      const expStr = exprCanonString(node.right);
      let baseStr;
      if (base.sign < 0 && !isEvenIntExpr(node.right)) {
        baseStr = "-" + base.body;
      } else {
        baseStr = base.body;
      }
      return { sign: 1, body: "P(" + baseStr + "," + expStr + ")" };
    }
    throw new Error("Unknown node kind: " + k);
  }

  function exprCanonString(node) {
    const sc = signedCanon(node);
    return sc.sign < 0 ? "-" + sc.body : sc.body;
  }

  function canonicalKey(expr) {
    return exprCanonString(expr);
  }

  // ------------------------------------------------------------------
  // TchislaSolver
  // ------------------------------------------------------------------

  class TchislaSolver {
    constructor(config) {
      this.cfg = config instanceof SolverConfig ? config : new SolverConfig(config);
      this.digits = this.cfg.digits;
      this.digitSet = new Set(this.digits);
      this.digitChars = new Set(this.digits.map((d) => String(d)));
      this.nonzeroDigits = this.digits.filter((d) => d > 0);

      // Packed fraction key config for DP maps:
      // key = num * fracStride + den (positive Number <= MAX_SAFE when canPackFrac)
      this._fracStride = this.cfg.maxDen + 1;
      this._canPackFrac = (this.cfg.maxVal + 1) * this._fracStride <= MAX_SAFE;

      // Effective maxFact bounded by maxVal
      this.factTable = [1];
      for (let i = 1; i <= this.cfg.maxFact; i++) {
        const f = this.factTable[this.factTable.length - 1] * i;
        if (f > this.cfg.maxVal) break;
        this.factTable.push(f);
      }
      this.effMaxFact = this.factTable.length - 1;

      // Inverse factorial map up to 20! (uses Number up to 18!, BigInt for 19! and 20!)
      this.invFact = new Map();
      let fb = 1n;
      for (let i = 1; i <= 20; i++) {
        fb *= BigInt(i);
        if (i >= 3) {
          this.invFact.set(normNonNegInt(fb), i);
        }
      }

      // Precompute power base limits for fast O(1) rejection in DP
      this.maxValBits = Math.max(1, bitLengthNum(this.cfg.maxVal));
      this.maxDenBits = Math.max(1, bitLengthNum(this.cfg.maxDen));
      this.maxBaseVal = TchislaSolver._buildMaxBaseTable(this.cfg.maxVal, this.maxValBits);
      this.maxBaseDen = TchislaSolver._buildMaxBaseTable(this.cfg.maxDen, this.maxDenBits);

      // DP tables indexed by digit count k = 1..builtK
      this.ints = [new Map()];
      this.fracs = [new Map()];
      this._intKeys = [[]];
      this._fracNums = [[]];
      this._fracDens = [[]];
      this._fracRefs = [[]];
      // Cached perfect power tables for integer values at each level
      // level k -> Map<expD, Array<origA, rootA, ...>>
      this._intPowers = [new Map()];

      // Global seen sets for cross-level deduplication (dedupAcrossLevels=true)
      this._seenInts = new Set();
      this._seenFracs = new Set();
      this.builtK = 0;
      this._deadline = null;
      this._tick = 0;
    }

    static _buildMaxBaseTable(limit, maxBits) {
      const tbl = [0, limit];
      const limitBig = BigInt(limit);
      for (let b = 2; b <= maxBits + 1; b++) {
        let r = Math.floor(Math.pow(limit, 1 / b));
        const bb = BigInt(b);
        while (powBigInt(BigInt(r + 1), bb) <= limitBig) r += 1;
        while (r > 0 && powBigInt(BigInt(r), bb) > limitBig) r -= 1;
        tbl.push(r);
      }
      return tbl;
    }

    _packFracKey(num, den) {
      if (this._canPackFrac) {
        return num * this._fracStride + den;
      }
      return num + "/" + den;
    }

    _packFracRef(num, den) {
      if (this._canPackFrac) {
        return -(num * this._fracStride + den);
      }
      return num + "/" + den;
    }

    _checkDeadline() {
      if (this._deadline !== null) {
        this._tick = (this._tick + 1) | 0;
        if ((this._tick & 255) === 0 && nowMs() > this._deadline) {
          throw new SearchTimeout();
        }
      }
    }

    _iterConcatValues(k) {
      if (k === 1) {
        const res = [];
        for (let i = 0; i < this.digits.length; i++) {
          const d = this.digits[i];
          if (d <= this.cfg.maxVal) res.push(d);
        }
        return res;
      }
      if (!this.cfg.allowConcat || this.nonzeroDigits.length === 0) return [];
      const maxVal = this.cfg.maxVal;
      const pow10 = Math.pow(10, k - 1);
      if (this.nonzeroDigits[0] * pow10 > maxVal) return [];
      let cur = this.nonzeroDigits.slice();
      const digits = this.digits;
      for (let step = 2; step <= k; step++) {
        const nxt = [];
        for (let ci = 0; ci < cur.length; ci++) {
          const base = cur[ci] * 10;
          if (base > maxVal) break;
          for (let di = 0; di < digits.length; di++) {
            const nv = base + digits[di];
            if (nv <= maxVal) nxt.push(nv);
          }
        }
        if (nxt.length === 0) return [];
        cur = nxt;
      }
      return cur;
    }

    _isValidConcat(val, k) {
      if (!isIntVal(val)) return false;
      if (typeof val === "number") {
        if (val < 0) return false;
        if (k === 1) return this.digitSet.has(val);
        if (!this.cfg.allowConcat || val === 0) return false;
      } else {
        if (val < 0n) return false;
        if (k === 1) return false;
        if (!this.cfg.allowConcat || val === 0n) return false;
      }
      const s = String(val);
      if (s.length !== k) return false;
      for (let i = 0; i < s.length; i++) {
        if (!this.digitChars.has(s[i])) return false;
      }
      return true;
    }

    _applyUnaryClosure(k, newInts, newFracNums, newFracDens) {
      const cfg = this.cfg;
      const allowFact = cfg.allowFact;
      const allowSqrt = cfg.allowSqrt;
      if (!allowFact && !allowSqrt) return;

      const intsK = this.ints[k];
      const fracsK = this.fracs[k];
      const dedup = cfg.dedupAcrossLevels;
      const seenInts = this._seenInts;
      const seenFracs = this._seenFracs;
      const effMaxFact = this.effMaxFact;
      const factTable = this.factTable;
      const canPack = this._canPackFrac;
      const stride = this._fracStride;

      const qi = newInts.slice();
      let idx = 0;
      while (idx < qi.length) {
        const v = qi[idx++];

        if (allowFact && v <= effMaxFact && (v === 0 || v >= 3)) {
          const fv = factTable[v];
          if (!intsK.has(fv) && (!dedup || !seenInts.has(fv))) {
            intsK.set(fv, ["!", v]);
            if (dedup) seenInts.add(fv);
            qi.push(fv);
          }
        }

        if (allowSqrt && v >= 4) {
          const r = isqrtNum(v);
          if (r * r === v) {
            if (!intsK.has(r) && (!dedup || !seenInts.has(r))) {
              intsK.set(r, ["S", v]);
              if (dedup) seenInts.add(r);
              qi.push(r);
            }
          }
        }
      }

      if (allowSqrt && newFracNums.length > 0) {
        const qfn = newFracNums.slice();
        const qfd = newFracDens.slice();
        let fidx = 0;
        while (fidx < qfn.length) {
          const fn = qfn[fidx];
          const fd = qfd[fidx];
          fidx += 1;
          const rn = isqrtNum(fn);
          if (rn * rn === fn) {
            const rd = isqrtNum(fd);
            if (rd * rd === fd) {
              const nkey = canPack ? rn * stride + rd : rn + "/" + rd;
              if (!fracsK.has(nkey) && (!dedup || !seenFracs.has(nkey))) {
                const childRef = canPack ? -(fn * stride + fd) : fn + "/" + fd;
                fracsK.set(nkey, ["S", childRef]);
                if (dedup) seenFracs.add(nkey);
                qfn.push(rn);
                qfd.push(rd);
              }
            }
          }
        }
      }
    }

    _buildPowerIndex(k) {
      if (!(this.cfg.allowPow && this.cfg.allowFracExp)) {
        this._intPowers.push(new Map());
        return;
      }
      const maxBits = this.maxValBits;
      const byExp = new Map();
      const keys = this._intKeys[k];
      for (let i = 0; i < keys.length; i++) {
        const v = keys[i];
        if (v <= 1) continue;
        const r = isqrtNum(v);
        if (r * r === v) {
          let list = byExp.get(2);
          if (!list) {
            list = [];
            byExp.set(2, list);
          }
          list.push(v, r);
        }
        const bl = bitLengthNum(v) - 1;
        const limit = bl < maxBits ? bl : maxBits;
        for (let e = 3; e <= limit; e++) {
          const re = exactIrootNum(v, e);
          if (re >= 2) {
            let list = byExp.get(e);
            if (!list) {
              list = [];
              byExp.set(e, list);
            }
            list.push(v, re);
          }
        }
      }
      this._intPowers.push(byExp);
    }

    buildUpTo(targetK) {
      while (this.builtK < targetK) {
        this._buildNextLevel();
      }
    }

    _buildNextLevel() {
      const k = this.builtK + 1;
      const cfg = this.cfg;
      const dedup = cfg.dedupAcrossLevels;
      const maxVal = cfg.maxVal;
      const maxDen = cfg.maxDen;
      const allowPow = cfg.allowPow;
      const allowFracExp = cfg.allowFracExp;
      const allowUnaryMinus = cfg.allowUnaryMinus;
      const allowSqrt = cfg.allowSqrt;
      const canPack = this._canPackFrac;
      const stride = this._fracStride;

      const intsK = new Map();
      const fracsK = new Map();
      this.ints.push(intsK);
      this.fracs.push(fracsK);

      const seenInts = this._seenInts;
      const seenFracs = this._seenFracs;

      const newInts = [];
      const newFracNums = [];
      const newFracDens = [];

      const addInt = (v, node) => {
        if (v >= 0 && v <= maxVal && !intsK.has(v) && (!dedup || !seenInts.has(v))) {
          intsK.set(v, node);
          if (dedup) seenInts.add(v);
          newInts.push(v);
        }
      };

      const addFrac = (num, den, node) => {
        if (num <= maxVal && den <= maxDen) {
          const fkey = canPack ? num * stride + den : num + "/" + den;
          if (!fracsK.has(fkey) && (!dedup || !seenFracs.has(fkey))) {
            fracsK.set(fkey, node);
            if (dedup) seenFracs.add(fkey);
            newFracNums.push(num);
            newFracDens.push(den);
          }
        }
      };

      // 1. Concatenated numbers of length k
      const concats = this._iterConcatValues(k);
      for (let ci = 0; ci < concats.length; ci++) {
        const cval = concats[ci];
        addInt(cval, ["C", cval, k]);
      }

      const maxValBits = this.maxValBits;
      const maxDenBits = this.maxDenBits;
      const maxBaseVal = this.maxBaseVal;
      const maxBaseDen = this.maxBaseDen;

      // 2. Combine dp[i] and dp[j] with i + j == k, i <= j
      const halfK = Math.floor(k / 2);
      for (let i = 1; i <= halfK; i++) {
        const j = k - i;
        const same = i === j;
        const ilist = this._intKeys[i];
        const jlist = this._intKeys[j];
        const fnumsI = this._fracNums[i];
        const fdensI = this._fracDens[i];
        const frefsI = this._fracRefs[i];
        const fnumsJ = this._fracNums[j];
        const fdensJ = this._fracDens[j];
        const frefsJ = this._fracRefs[j];
        const intsI = this.ints[i];
        const intsJ = this.ints[j];

        // --- (A) int x int ---
        if (same) {
          const nI = ilist.length;
          for (let idxA = 0; idxA < nI; idxA++) {
            if ((idxA & 63) === 0) this._checkDeadline();
            const a = ilist[idxA];
            const aIsSub = intsI.get(a)[0] === "-";

            // a == b
            const s0 = a + a;
            if (s0 <= maxVal) addInt(s0, ["+", i, a, i, a]);
            addInt(0, ["-", i, a, i, a]);
            const p0 = a * a;
            if (p0 <= maxVal) addInt(p0, ["*", i, a, i, a]);
            if (a > 0) {
              addInt(1, ["/", i, a, i, a]);
              if (allowPow) {
                if (a === 1) {
                  addInt(1, ["^", i, 1, i, 1]);
                } else if (a <= maxValBits && a <= maxBaseVal[a]) {
                  addInt(Math.pow(a, a), ["^", i, a, i, a]);
                }
                if (allowUnaryMinus && a >= 2 && a <= maxDenBits && a <= maxBaseDen[a]) {
                  addFrac(1, Math.pow(a, a), ["^-", i, a, i, a]);
                }
              }
            }

            // a != b
            for (let idxB = idxA + 1; idxB < nI; idxB++) {
              const b = ilist[idxB];
              const s = a + b;
              if (s <= maxVal) addInt(s, ["+", i, a, i, b]);
              if (a >= b) {
                addInt(a - b, ["-", i, a, i, b]);
              } else {
                addInt(b - a, ["-", i, b, i, a]);
              }
              const p = a * b;
              if (p <= maxVal) addInt(p, ["*", i, a, i, b]);
              if (b > 0) {
                if (a === 0) {
                  addInt(0, ["/", i, 0, i, b]);
                } else if (a % b === 0) {
                  addInt(a / b, ["/", i, a, i, b]);
                } else {
                  const g = gcdNum(a, b);
                  addFrac(a / g, b / g, ["/", i, a, i, b]);
                }
              }
              if (a > 0) {
                if (b === 0) {
                  addInt(0, ["/", i, 0, i, a]);
                } else if (b % a === 0) {
                  addInt(b / a, ["/", i, b, i, a]);
                } else {
                  const g = gcdNum(b, a);
                  addFrac(b / g, a / g, ["/", i, b, i, a]);
                }
              }
              if (allowPow) {
                const bIsSub = intsI.get(b)[0] === "-";
                TchislaSolver._addIntIntPow(
                  a, b, i, i, addInt, addFrac,
                  maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
                  allowUnaryMinus, allowSqrt, bIsSub
                );
                TchislaSolver._addIntIntPow(
                  b, a, i, i, addInt, addFrac,
                  maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
                  allowUnaryMinus, allowSqrt, aIsSub
                );
              }
            }
          }
        } else {
          const nI = ilist.length;
          const nJ = jlist.length;
          for (let idxA = 0; idxA < nI; idxA++) {
            if ((idxA & 63) === 0) this._checkDeadline();
            const a = ilist[idxA];
            const aIsSub = intsI.get(a)[0] === "-";
            for (let idxB = 0; idxB < nJ; idxB++) {
              const b = jlist[idxB];
              const s = a + b;
              if (s <= maxVal) addInt(s, ["+", i, a, j, b]);
              if (a >= b) {
                addInt(a - b, ["-", i, a, j, b]);
              } else {
                addInt(b - a, ["-", j, b, i, a]);
              }
              const p = a * b;
              if (p <= maxVal) addInt(p, ["*", i, a, j, b]);
              if (b > 0) {
                if (a === 0) {
                  addInt(0, ["/", i, 0, j, b]);
                } else if (a % b === 0) {
                  addInt(a / b, ["/", i, a, j, b]);
                } else {
                  const g = gcdNum(a, b);
                  addFrac(a / g, b / g, ["/", i, a, j, b]);
                }
              }
              if (a > 0) {
                if (b === 0) {
                  addInt(0, ["/", j, 0, i, a]);
                } else if (b % a === 0) {
                  addInt(b / a, ["/", j, b, i, a]);
                } else {
                  const g = gcdNum(b, a);
                  addFrac(b / g, a / g, ["/", j, b, i, a]);
                }
              }
              if (allowPow) {
                const bIsSub = intsJ.get(b)[0] === "-";
                TchislaSolver._addIntIntPow(
                  a, b, i, j, addInt, addFrac,
                  maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
                  allowUnaryMinus, allowSqrt, bIsSub
                );
                TchislaSolver._addIntIntPow(
                  b, a, j, i, addInt, addFrac,
                  maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
                  allowUnaryMinus, allowSqrt, aIsSub
                );
              }
            }
          }
        }

        // --- (B) int x frac (both directions if i != j) ---
        const pairsIF = [[i, ilist, j, fnumsJ, fdensJ, frefsJ]];
        if (!same) {
          pairsIF.push([j, jlist, i, fnumsI, fdensI, frefsI]);
        }

        for (let pi = 0; pi < pairsIF.length; pi++) {
          const ki = pairsIF[pi][0];
          const kInts = pairsIF[pi][1];
          const kf = pairsIF[pi][2];
          const kFnums = pairsIF[pi][3];
          const kFdens = pairsIF[pi][4];
          const kFrefs = pairsIF[pi][5];
          const nInts = kInts.length;
          const nFracs = kFnums.length;
          if (nInts === 0 || nFracs === 0) continue;

          for (let ai = 0; ai < nInts; ai++) {
            if ((ai & 63) === 0) this._checkDeadline();
            const a = kInts[ai];
            if (a === 0) {
              for (let fi = 0; fi < nFracs; fi++) {
                const fn = kFnums[fi];
                const fd = kFdens[fi];
                const fref = kFrefs[fi];
                addFrac(fn, fd, ["+", ki, 0, kf, fref]);
                addInt(0, ["*", ki, 0, kf, fref]);
                addInt(0, ["/", ki, 0, kf, fref]);
                if (allowPow) {
                  addInt(1, ["^", kf, fref, ki, 0]);
                  if (allowFracExp) {
                    addInt(0, ["^", ki, 0, kf, fref]);
                  }
                }
              }
              continue;
            }

            for (let fi = 0; fi < nFracs; fi++) {
              const fn = kFnums[fi];
              const fd = kFdens[fi];
              const fref = kFrefs[fi];

              // a + fn/fd and |a - fn/fd| (always reduced since gcd(fn, fd) == 1)
              const afd = a * fd;
              if (afd <= MAX_SAFE - fn) {
                addFrac(afd + fn, fd, ["+", ki, a, kf, fref]);
                if (afd >= fn) {
                  addFrac(afd - fn, fd, ["-", ki, a, kf, fref]);
                } else {
                  addFrac(fn - afd, fd, ["-", kf, fref, ki, a]);
                }
              } else {
                // Overflow guard if maxVal * maxDen approaches 2^53
                const afdB = BigInt(a) * BigInt(fd);
                const fnB = BigInt(fn);
                const maxValB = BigInt(maxVal);
                const sumB = afdB + fnB;
                if (sumB <= maxValB) addFrac(Number(sumB), fd, ["+", ki, a, kf, fref]);
                if (afdB >= fnB) {
                  const diffB = afdB - fnB;
                  if (diffB <= maxValB) addFrac(Number(diffB), fd, ["-", ki, a, kf, fref]);
                } else {
                  const diffB = fnB - afdB;
                  if (diffB <= maxValB) addFrac(Number(diffB), fd, ["-", kf, fref, ki, a]);
                }
              }

              // a * (fn/fd)
              const g1 = gcdNum(a, fd);
              if (g1 === fd) {
                addInt((a / fd) * fn, ["*", ki, a, kf, fref]);
              } else {
                addFrac((a / g1) * fn, fd / g1, ["*", ki, a, kf, fref]);
              }

              // a / (fn/fd) = (a * fd) / fn
              const g2 = gcdNum(a, fn);
              if (g2 === fn) {
                addInt((a / fn) * fd, ["/", ki, a, kf, fref]);
              } else {
                addFrac((a / g2) * fd, fn / g2, ["/", ki, a, kf, fref]);
              }

              // (fn/fd) / a = fn / (fd * a)
              const g3 = gcdNum(fn, a);
              addFrac(fn / g3, fd * (a / g3), ["/", kf, fref, ki, a]);

              // (fn/fd) ^ a (integer exponent)
              if (allowPow) {
                if (a === 1) {
                  addFrac(fn, fd, ["^", kf, fref, ki, 1]);
                } else if (a <= maxDenBits && fd <= maxBaseDen[a] && fn <= maxBaseVal[a]) {
                  addFrac(Math.pow(fn, a), Math.pow(fd, a), ["^", kf, fref, ki, a]);
                }
                if (allowUnaryMinus) {
                  if (a === 1) {
                    if (fn === 1) {
                      addInt(fd, ["^-", kf, fref, ki, 1]);
                    } else {
                      addFrac(fd, fn, ["^-", kf, fref, ki, 1]);
                    }
                  } else if (a <= maxValBits && fd <= maxBaseVal[a]) {
                    if (fn === 1) {
                      addInt(Math.pow(fd, a), ["^-", kf, fref, ki, a]);
                    } else if (a <= maxDenBits && fn <= maxBaseDen[a]) {
                      addFrac(Math.pow(fd, a), Math.pow(fn, a), ["^-", kf, fref, ki, a]);
                    }
                  }
                }
              }
            }
          }

          // int ^ frac (using precomputed perfect powers)
          if (allowPow && allowFracExp) {
            const powIdx = this._intPowers[ki];
            if (powIdx.size > 0) {
              for (let fi = 0; fi < nFracs; fi++) {
                const fn = kFnums[fi];
                const fd = kFdens[fi];
                const fref = kFrefs[fi];
                const roots = powIdx.get(fd);
                if (!roots) continue;
                if (fn <= maxValBits) {
                  const mb = maxBaseVal[fn];
                  for (let ri = 0; ri < roots.length; ri += 2) {
                    const origA = roots[ri];
                    const rootA = roots[ri + 1];
                    if (rootA <= mb) {
                      addInt(Math.pow(rootA, fn), ["^", ki, origA, kf, fref]);
                    }
                  }
                }
                if (allowUnaryMinus && fn <= maxDenBits) {
                  const mb = maxBaseDen[fn];
                  for (let ri = 0; ri < roots.length; ri += 2) {
                    const origA = roots[ri];
                    const rootA = roots[ri + 1];
                    if (rootA <= mb) {
                      addFrac(1, Math.pow(rootA, fn), ["^-", ki, origA, kf, fref]);
                    }
                  }
                }
              }
            }
            if (this.ints[ki].has(1)) {
              for (let fi = 0; fi < nFracs; fi++) {
                addInt(1, ["^", ki, 1, kf, kFrefs[fi]]);
              }
            }
          }
        }

        // --- (C) frac x frac ---
        const nfI = fnumsI.length;
        const nfJ = fnumsJ.length;
        if (nfI > 0 && nfJ > 0) {
          if (same) {
            for (let idxA = 0; idxA < nfI; idxA++) {
              if ((idxA & 63) === 0) this._checkDeadline();
              const an = fnumsI[idxA];
              const ad = fdensI[idxA];
              const faRef = frefsI[idxA];
              // fa == fb
              const g2 = ad % 2 === 0 ? 2 : 1;
              if (g2 === ad) {
                addInt(an, ["+", i, faRef, i, faRef]);
              } else {
                addFrac(an * (2 / g2), ad / g2, ["+", i, faRef, i, faRef]);
              }
              addInt(0, ["-", i, faRef, i, faRef]);
              addInt(1, ["/", i, faRef, i, faRef]);
              if (ad * ad <= maxDen && an * an <= maxVal) {
                addFrac(an * an, ad * ad, ["*", i, faRef, i, faRef]);
              }
              for (let idxB = idxA + 1; idxB < nfI; idxB++) {
                TchislaSolver._addFracFrac(
                  an, ad, faRef,
                  fnumsI[idxB], fdensI[idxB], frefsI[idxB],
                  i, i, addInt, addFrac,
                  allowPow, allowFracExp, allowUnaryMinus,
                  maxVal, maxDen
                );
              }
            }
          } else {
            for (let idxA = 0; idxA < nfI; idxA++) {
              if ((idxA & 63) === 0) this._checkDeadline();
              const an = fnumsI[idxA];
              const ad = fdensI[idxA];
              const faRef = frefsI[idxA];
              for (let idxB = 0; idxB < nfJ; idxB++) {
                TchislaSolver._addFracFrac(
                  an, ad, faRef,
                  fnumsJ[idxB], fdensJ[idxB], frefsJ[idxB],
                  i, j, addInt, addFrac,
                  allowPow, allowFracExp, allowUnaryMinus,
                  maxVal, maxDen
                );
              }
            }
          }
        }
      }

      // 3. Unary closure (! and sqrt) over newly discovered values at level k
      this._applyUnaryClosure(k, newInts, newFracNums, newFracDens);

      // 4. Cache key lists & perfect-power index for level k
      const intKeyList = Array.from(intsK.keys());
      this._intKeys.push(intKeyList);

      const fNums = [];
      const fDens = [];
      const fRefs = [];
      if (canPack) {
        for (const fkey of fracsK.keys()) {
          const fd = fkey % stride;
          const fn = (fkey - fd) / stride;
          fNums.push(fn);
          fDens.push(fd);
          fRefs.push(-fkey);
        }
      } else {
        for (const fkey of fracsK.keys()) {
          const slash = fkey.indexOf("/");
          fNums.push(Number(fkey.slice(0, slash)));
          fDens.push(Number(fkey.slice(slash + 1)));
          fRefs.push(fkey);
        }
      }
      this._fracNums.push(fNums);
      this._fracDens.push(fDens);
      this._fracRefs.push(fRefs);

      this._buildPowerIndex(k);
      this.builtK = k;
    }

    static _addIntIntPow(
      a, b, ka, kb, addInt, addFrac,
      maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
      allowUnaryMinus, allowSqrt, bIsSub
    ) {
      if (b === 0) {
        if (a > 0) addInt(1, ["^", ka, a, kb, 0]);
        return;
      }
      if (a === 0) {
        addInt(0, ["^", ka, 0, kb, b]);
        return;
      }
      if (a === 1) {
        addInt(1, ["^", ka, 1, kb, b]);
        return;
      }
      if (b === 1) {
        addInt(a, ["^", ka, a, kb, 1]);
      } else if (b <= maxValBits && a <= maxBaseVal[b]) {
        addInt(Math.pow(a, b), ["^", ka, a, kb, b]);
      } else if (allowSqrt && b % 2 === 0) {
        // Capture √(a^b) and √(√(a^b)) even when a^b itself exceeds maxVal
        const b2 = b / 2;
        if (b2 <= maxValBits && a <= maxBaseVal[b2]) {
          addInt(Math.pow(a, b2), ["SP", 1, ka, a, kb, b]);
        } else if (b2 % 2 === 0) {
          const b4 = b2 / 2;
          if (b4 <= maxValBits && a <= maxBaseVal[b4]) {
            addInt(Math.pow(a, b4), ["SP", 2, ka, a, kb, b]);
          }
        }
      }
      if ((allowUnaryMinus || bIsSub) && b <= maxDenBits && a <= maxBaseDen[b]) {
        addFrac(1, Math.pow(a, b), ["^-", ka, a, kb, b]);
      }
    }

    static _addFracFrac(
      an, ad, faRef,
      bn, bd, fbRef,
      ka, kb, addInt, addFrac,
      allowPow, allowFracExp, allowUnaryMinus,
      maxVal, maxDen
    ) {
      const gd = gcdNum(ad, bd);
      const adG = ad / gd;
      const bdG = bd / gd;
      const lcmD = adG * bd;

      // Add / Sub
      if (lcmD <= maxDen || gd > 1) {
        const t1 = an * bdG;
        const t2 = bn * adG;
        if (t1 <= 4e15 && t2 <= 4e15) {
          const sNum = t1 + t2;
          const gs = gcdNum(sNum, lcmD);
          const sd = lcmD / gs;
          if (sd === 1) {
            addInt(sNum / gs, ["+", ka, faRef, kb, fbRef]);
          } else if (sd <= maxDen) {
            addFrac(sNum / gs, sd, ["+", ka, faRef, kb, fbRef]);
          }

          const dNum = t1 - t2;
          if (dNum === 0) {
            addInt(0, ["-", ka, faRef, kb, fbRef]);
          } else if (dNum > 0) {
            const gd2 = gcdNum(dNum, lcmD);
            const dd = lcmD / gd2;
            if (dd === 1) {
              addInt(dNum / gd2, ["-", ka, faRef, kb, fbRef]);
            } else if (dd <= maxDen) {
              addFrac(dNum / gd2, dd, ["-", ka, faRef, kb, fbRef]);
            }
          } else {
            const absD = -dNum;
            const gd2 = gcdNum(absD, lcmD);
            const dd = lcmD / gd2;
            if (dd === 1) {
              addInt(absD / gd2, ["-", kb, fbRef, ka, faRef]);
            } else if (dd <= maxDen) {
              addFrac(absD / gd2, dd, ["-", kb, fbRef, ka, faRef]);
            }
          }
        } else {
          // BigInt overflow guard
          const t1B = BigInt(an) * BigInt(bdG);
          const t2B = BigInt(bn) * BigInt(adG);
          const lcmB = BigInt(lcmD);
          const maxValB = BigInt(maxVal);
          const maxDenB = BigInt(maxDen);

          const sNumB = t1B + t2B;
          const gsB = gcdBig(sNumB, lcmB);
          const sdB = lcmB / gsB;
          const snB = sNumB / gsB;
          if (sdB === 1n) {
            if (snB <= maxValB) addInt(Number(snB), ["+", ka, faRef, kb, fbRef]);
          } else if (sdB <= maxDenB && snB <= maxValB) {
            addFrac(Number(snB), Number(sdB), ["+", ka, faRef, kb, fbRef]);
          }

          const dNumB = t1B - t2B;
          if (dNumB === 0n) {
            addInt(0, ["-", ka, faRef, kb, fbRef]);
          } else if (dNumB > 0n) {
            const gd2B = gcdBig(dNumB, lcmB);
            const ddB = lcmB / gd2B;
            const dnB = dNumB / gd2B;
            if (ddB === 1n) {
              if (dnB <= maxValB) addInt(Number(dnB), ["-", ka, faRef, kb, fbRef]);
            } else if (ddB <= maxDenB && dnB <= maxValB) {
              addFrac(Number(dnB), Number(ddB), ["-", ka, faRef, kb, fbRef]);
            }
          } else {
            const absDB = -dNumB;
            const gd2B = gcdBig(absDB, lcmB);
            const ddB = lcmB / gd2B;
            const dnB = absDB / gd2B;
            if (ddB === 1n) {
              if (dnB <= maxValB) addInt(Number(dnB), ["-", kb, fbRef, ka, faRef]);
            } else if (ddB <= maxDenB && dnB <= maxValB) {
              addFrac(Number(dnB), Number(ddB), ["-", kb, fbRef, ka, faRef]);
            }
          }
        }
      }

      // Mul
      const g1 = gcdNum(an, bd);
      const g2 = gcdNum(bn, ad);
      const md = (ad / g2) * (bd / g1);
      if (md === 1) {
        addInt((an / g1) * (bn / g2), ["*", ka, faRef, kb, fbRef]);
      } else if (md <= maxDen) {
        addFrac((an / g1) * (bn / g2), md, ["*", ka, faRef, kb, fbRef]);
      }

      // Div: fa / fb and fb / fa
      const gn = gcdNum(an, bn);
      const q1N = (an / gn) * bdG;
      const q1D = adG * (bn / gn);
      if (q1D === 1) {
        addInt(q1N, ["/", ka, faRef, kb, fbRef]);
      } else if (q1D <= maxDen) {
        addFrac(q1N, q1D, ["/", ka, faRef, kb, fbRef]);
      }

      if (q1N === 1) {
        addInt(q1D, ["/", kb, fbRef, ka, faRef]);
      } else if (q1N <= maxDen) {
        addFrac(q1D, q1N, ["/", kb, fbRef, ka, faRef]);
      }

      // Pow: fa ^ fb and fb ^ fa (fractional base and exponent)
      if (allowPow && allowFracExp) {
        const fa = [an, ad];
        const fb = [bn, bd];
        const r1 = valPowExact(fa, fb, maxVal, maxDen, false, true);
        if (r1 !== null) {
          if (typeof r1 === "number") addInt(r1, ["^", ka, faRef, kb, fbRef]);
          else addFrac(r1[0], r1[1], ["^", ka, faRef, kb, fbRef]);
        }
        const r2 = valPowExact(fb, fa, maxVal, maxDen, false, true);
        if (r2 !== null) {
          if (typeof r2 === "number") addInt(r2, ["^", kb, fbRef, ka, faRef]);
          else addFrac(r2[0], r2[1], ["^", kb, fbRef, ka, faRef]);
        }
        if (allowUnaryMinus) {
          const r3 = valPowExact(fa, fb, maxVal, maxDen, true, true);
          if (r3 !== null) {
            if (typeof r3 === "number") addInt(r3, ["^-", ka, faRef, kb, fbRef]);
            else addFrac(r3[0], r3[1], ["^-", ka, faRef, kb, fbRef]);
          }
          const r4 = valPowExact(fb, fa, maxVal, maxDen, true, true);
          if (r4 !== null) {
            if (typeof r4 === "number") addInt(r4, ["^-", kb, fbRef, ka, faRef]);
            else addFrac(r4[0], r4[1], ["^-", kb, fbRef, ka, faRef]);
          }
        }
      }
    }

    // ------------------------------------------------------------------
    // Expression reconstruction from DP tables
    // ------------------------------------------------------------------

    reconstruct(k, ref) {
      let node;
      if (typeof ref === "number") {
        if (ref >= 0) {
          node = this.ints[k].get(ref);
        } else {
          node = this.fracs[k].get(-ref);
        }
      } else if (Array.isArray(ref)) {
        const fkey = this._packFracKey(ref[0], ref[1]);
        node = this.fracs[k].get(fkey);
      } else {
        node = this.fracs[k].get(ref);
      }

      const tag = node[0];
      if (tag === "C") {
        return new ExprTree("C", { value: node[1], digitCount: node[2] });
      }
      if (tag === "!") {
        const child = this.reconstruct(k, node[1]);
        return new ExprTree("!", { left: child, digitCount: k });
      }
      if (tag === "S") {
        const child = this.reconstruct(k, node[1]);
        return new ExprTree("S", { left: child, digitCount: k });
      }
      if (tag === "SP") {
        const r = node[1];
        const lt = this.reconstruct(node[2], node[3]);
        const rt = this.reconstruct(node[4], node[5]);
        let cur = new ExprTree("^", { left: lt, right: rt, digitCount: k });
        for (let step = 0; step < r; step++) {
          cur = new ExprTree("S", { left: cur, digitCount: k });
        }
        return cur;
      }
      const lt = this.reconstruct(node[1], node[2]);
      const rt = this.reconstruct(node[3], node[4]);
      if (tag === "^-") {
        let nrt = rt.negated(this.cfg.allowUnaryMinus);
        if (nrt === null) nrt = rt.negated(true);
        return new ExprTree("^", { left: lt, right: nrt, digitCount: k });
      }
      return new ExprTree(tag, { left: lt, right: rt, digitCount: k });
    }

    _anyExpr(k, nonzero) {
      if (k <= this.builtK) {
        const ints = this._intKeys[k];
        for (let i = 0; i < ints.length; i++) {
          const v = ints[i];
          if (!nonzero || v > 0) {
            return this.reconstruct(k, v);
          }
        }
        const frefs = this._fracRefs[k];
        if (frefs.length > 0) {
          return this.reconstruct(k, frefs[0]);
        }
        return null;
      }
      if (this.nonzeroDigits.length > 0) {
        const nz = this.nonzeroDigits[0];
        if (k === 1 || this.cfg.allowConcat) {
          const val = normNonNegInt(BigInt(String(nz).repeat(k)));
          return new ExprTree("C", { value: val, digitCount: k });
        }
        let expr = new ExprTree("C", { value: nz, digitCount: 1 });
        for (let c = 2; c <= k; c++) {
          expr = new ExprTree("+", {
            left: expr,
            right: new ExprTree("C", { value: nz, digitCount: 1 }),
            digitCount: c,
          });
        }
        return expr;
      }
      // Only digit 0 available
      if (!nonzero) {
        let expr = new ExprTree("C", { value: 0, digitCount: 1 });
        for (let c = 2; c <= k; c++) {
          expr = new ExprTree("+", {
            left: expr,
            right: new ExprTree("C", { value: 0, digitCount: 1 }),
            digitCount: c,
          });
        }
        return expr;
      }
      if (this.cfg.allowFact) {
        let expr = new ExprTree("!", {
          left: new ExprTree("C", { value: 0, digitCount: 1 }),
          digitCount: 1,
        });
        for (let c = 2; c <= k; c++) {
          expr = new ExprTree("+", {
            left: expr,
            right: new ExprTree("C", { value: 0, digitCount: 1 }),
            digitCount: c,
          });
        }
        return expr;
      }
      return null;
    }

    // ------------------------------------------------------------------
    // Meet-in-the-middle recursive inverse search
    // ------------------------------------------------------------------

    _hasInDp(k, val) {
      if (typeof val === "number") {
        return this.ints[k].has(val);
      }
      if (typeof val === "bigint") {
        return false; // DP tables only store values <= maxVal <= MAX_SAFE
      }
      const num = val[0];
      const den = val[1];
      if (typeof num !== "number" || typeof den !== "number") return false;
      if (num > this.cfg.maxVal || den > this.cfg.maxDen) return false;
      const fkey = this._packFracKey(num, den);
      return this.fracs[k].has(fkey);
    }

    _lookupDp(k, val) {
      if (typeof val === "number") {
        return this.ints[k].has(val) ? this.reconstruct(k, val) : null;
      }
      if (typeof val === "bigint") {
        return null;
      }
      const num = val[0];
      const den = val[1];
      if (typeof num !== "number" || typeof den !== "number") return null;
      if (num > this.cfg.maxVal || den > this.cfg.maxDen) return null;
      const fkey = this._packFracKey(num, den);
      return this.fracs[k].has(fkey) ? this.reconstruct(k, this._canPackFrac ? -fkey : fkey) : null;
    }

    _reconstructVal(k, val) {
      if (typeof val === "number") return this.reconstruct(k, val);
      const fref = this._packFracRef(val[0], val[1]);
      return this.reconstruct(k, fref);
    }

    _unaryInverseClosure(target, maxSqrtDepth) {
      const cfg = this.cfg;
      const invMaxNum = Math.max(cfg.maxVal * 100, 1e12);
      const invMaxDen = Math.max(cfg.maxDen * 100, 1e7);
      const invMaxNumBig = BigInt(invMaxNum);
      const invMaxDenBig = BigInt(invMaxDen);

      const results = [[target, []]];
      const seen = new Set([valKey(target)]);
      const queue = [[target, [], 0]];

      let idx = 0;
      while (idx < queue.length) {
        const entry = queue[idx++];
        const v = entry[0];
        const ops = entry[1];
        const sdepth = entry[2];

        // Inverse of '!': v == m! -> preimage m
        if (cfg.allowFact && isIntVal(v)) {
          const m = this.invFact.get(v);
          if (m !== undefined) {
            if (!seen.has(m)) {
              seen.add(m);
              const nops = ["!", ...ops];
              results.push([m, nops]);
              queue.push([m, nops, sdepth]);
            }
          } else if (v === 1 && !seen.has(0)) {
            seen.add(0);
            const nops = ["!", ...ops];
            results.push([0, nops]);
            queue.push([0, nops, sdepth]);
          }
        }

        // Inverse of '√': v == √(v^2) -> preimage v^2
        if (cfg.allowSqrt && sdepth < maxSqrtDepth && !valIsZero(v) && !valIsOne(v)) {
          if (isIntVal(v)) {
            if (typeof v === "number") {
              const sq = v * v;
              if (sq <= invMaxNum) {
                const sqNorm = sq <= MAX_SAFE ? sq : BigInt(v) * BigInt(v);
                const sk = valKey(sqNorm);
                if (!seen.has(sk)) {
                  seen.add(sk);
                  const nops = ["S", ...ops];
                  results.push([sqNorm, nops]);
                  queue.push([sqNorm, nops, sdepth + 1]);
                }
              }
            } else {
              const sqB = v * v;
              if (sqB <= invMaxNumBig) {
                const sqNorm = normNonNegInt(sqB);
                const sk = valKey(sqNorm);
                if (!seen.has(sk)) {
                  seen.add(sk);
                  const nops = ["S", ...ops];
                  results.push([sqNorm, nops]);
                  queue.push([sqNorm, nops, sdepth + 1]);
                }
              }
            }
          } else {
            const vnB = BigInt(v[0]);
            const vdB = BigInt(v[1]);
            const sqnB = vnB * vnB;
            const sqdB = vdB * vdB;
            if (sqnB <= invMaxNumBig && sqdB <= invMaxDenBig) {
              const sq = [normNonNegInt(sqnB), normNonNegInt(sqdB)];
              const sk = valKey(sq);
              if (!seen.has(sk)) {
                seen.add(sk);
                const nops = ["S", ...ops];
                results.push([sq, nops]);
                queue.push([sq, nops, sdepth + 1]);
              }
            }
          }
        }
      }

      return results;
    }

    static _wrapUnary(expr, ops) {
      let cur = expr;
      for (let i = 0; i < ops.length; i++) {
        cur = new ExprTree(ops[i], { left: cur, digitCount: cur.digitCount });
      }
      return cur;
    }

    static _verifyPow(x, y, t, negExp) {
      const tNum = isIntVal(t) ? t : t[0];
      const tDen = isIntVal(t) ? 1 : t[1];
      const maxNum = intCmp(tNum, 1) > 0 ? tNum : 1;
      const maxDen = intCmp(tDen, 1) > 0 ? tDen : 1;
      const res = valPowExact(x, y, maxNum, maxDen, negExp, true);
      return res !== null && valEq(res, t);
    }

    _inverseCandidatesForX(t, x) {
      const cands = [];
      const cfg = this.cfg;

      // + : x + y = t => y = t - x (when t >= x)
      const subRes = valSubAbs(t, x);
      const diff = subRes[0];
      const tGeX = subRes[1];
      if (tGeX) {
        cands.push(["+", true, diff]);
      }
      // - : x - y = t => y = x - t (when x >= t)
      if (!tGeX || valIsZero(diff)) {
        cands.push(["-", true, diff]);
      }
      // - : y - x = t => y = t + x
      cands.push(["-", false, valAdd(t, x)]);

      // * and / (when x != 0)
      if (!valIsZero(x)) {
        const q = valDiv(t, x);
        if (q !== null) cands.push(["*", true, q]);
        // / : y / x = t => y = t * x
        cands.push(["/", false, valMul(t, x)]);
      }

      // / : x / y = t => y = x / t (t != 0, x != 0)
      if (!valIsZero(t) && !valIsZero(x)) {
        const q = valDiv(x, t);
        if (q !== null) cands.push(["/", true, q]);
      }

      // ^ : x^y = t and y^x = t
      if (cfg.allowPow) {
        const maxExpDen = Math.min(cfg.maxDen, 64);

        // Case 1: x ^ y = t (solve for y)
        if (valIsOne(t)) {
          if (!valIsZero(x) && !valIsOne(x)) {
            cands.push(["^", true, 0]);
          }
        } else if (!valIsZero(x) && !valIsOne(x) && !valIsZero(t)) {
          const lx = valLog(x);
          const lt = valLog(t);
          const r = lt / lx;
          if (r > 0) {
            const kInt = Math.round(r);
            if (kInt >= 1 && Math.abs(r - kInt) < 1e-9) {
              if (TchislaSolver._verifyPow(x, kInt, t, false)) {
                cands.push(["^", true, kInt]);
              }
            } else if (cfg.allowFracExp && r < 1e6) {
              const fr = limitDenominator(r, maxExpDen);
              if (fr !== null && fr[0] > 0 && fr[1] > 1) {
                if (TchislaSolver._verifyPow(x, fr, t, false)) {
                  cands.push(["^", true, fr]);
                }
              }
            }
          } else if (r < 0 && cfg.allowUnaryMinus) {
            const nr = -r;
            const kInt = Math.round(nr);
            if (kInt >= 1 && Math.abs(nr - kInt) < 1e-9) {
              if (TchislaSolver._verifyPow(x, kInt, t, true)) {
                cands.push(["^-", true, kInt]);
              }
            } else if (cfg.allowFracExp && nr < 1e6) {
              const fr = limitDenominator(nr, maxExpDen);
              if (fr !== null && fr[0] > 0 && fr[1] > 1) {
                if (TchislaSolver._verifyPow(x, fr, t, true)) {
                  cands.push(["^-", true, fr]);
                }
              }
            }
          }
        }

        // Case 2: y ^ x = t (solve for y)
        if (valIsOne(x)) {
          cands.push(["^", false, t]);
          if (cfg.allowUnaryMinus && !valIsZero(t)) {
            const invT = valDiv(1, t);
            if (invT !== null) cands.push(["^-", false, invT]);
          }
        } else if (!valIsZero(x) && !valIsZero(t)) {
          let xn = 0;
          let xd = 0;
          if (isIntVal(x)) {
            xn = x;
            xd = 1;
          } else if (cfg.allowFracExp) {
            xn = x[0];
            xd = x[1];
          }
          if (intCmp(xn, 0) > 0) {
            const expVal = intCmp(xn, 1) > 0 ? [xd, xn] : xd;
            const maxNum = cfg.maxVal * 100;
            const maxDen = cfg.maxDen * 100;
            const yPos = valPowExact(t, expVal, maxNum, maxDen, false, true);
            if (yPos !== null) cands.push(["^", false, yPos]);
            if (cfg.allowUnaryMinus) {
              const yNeg = valPowExact(t, expVal, maxNum, maxDen, true, true);
              if (yNeg !== null) cands.push(["^-", false, yNeg]);
            }
          }
        }
      }

      return cands;
    }

    _checkWildcards(t, x, ki, kj) {
      if (valIsZero(t) && valIsZero(x)) {
        const yt = this._anyExpr(kj, false);
        if (yt !== null) {
          return new ExprTree("*", {
            left: this.reconstruct(ki, 0),
            right: yt,
            digitCount: ki + kj,
          });
        }
      }
      if (this.cfg.allowPow) {
        if (valIsOne(t) && valIsOne(x)) {
          const yt = this._anyExpr(kj, false);
          if (yt !== null) {
            return new ExprTree("^", {
              left: this.reconstruct(ki, 1),
              right: yt,
              digitCount: ki + kj,
            });
          }
        }
        if (valIsOne(t) && valIsZero(x)) {
          const yt = this._anyExpr(kj, true);
          if (yt !== null) {
            return new ExprTree("^", {
              left: yt,
              right: this.reconstruct(ki, 0),
              digitCount: ki + kj,
            });
          }
        }
      }
      return null;
    }

    _buildBinExpr(op, xIsLeft, ki, xRef, kj, yt) {
      const xt = this.reconstruct(ki, xRef);
      const total = ki + kj;
      if (op === "^-") {
        if (xIsLeft) {
          return new ExprTree("^", {
            left: xt,
            right: yt.negated(true),
            digitCount: total,
          });
        }
        return new ExprTree("^", {
          left: yt,
          right: xt.negated(true),
          digitCount: total,
        });
      }
      if (xIsLeft) {
        return new ExprTree(op, { left: xt, right: yt, digitCount: total });
      }
      return new ExprTree(op, { left: yt, right: xt, digitCount: total });
    }

    _searchTarget(target, n, failed, maxSqrtDepth) {
      const sqDepth = maxSqrtDepth !== undefined ? maxSqrtDepth : 2;
      if (n <= this.builtK) {
        return this._lookupDp(n, target);
      }

      this._checkDeadline();

      const key = n + ":" + valKey(target);
      if (failed.has(key)) return null;

      // Preimages via inverse unary ops (e.g. target = √(t^2) or target = m!)
      const preimages = this._unaryInverseClosure(target, sqDepth);

      // 1. O(n) direct concatenation check
      for (let pi = 0; pi < preimages.length; pi++) {
        const t = preimages[pi][0];
        const uops = preimages[pi][1];
        if (this._isValidConcat(t, n)) {
          return TchislaSolver._wrapUnary(new ExprTree("C", { value: t, digitCount: n }), uops);
        }
      }

      // 2. Binary splits (i, j) with i + j == n, i <= j
      const splitsDirect = [];
      const splitsRecurse = [];
      const halfN = Math.floor(n / 2);
      for (let i = 1; i <= halfN; i++) {
        const j = n - i;
        if (j <= this.builtK) {
          splitsDirect.push([i, j]);
        } else if (i <= this.builtK) {
          splitsRecurse.push([i, j]);
        }
      }

      // Direct splits: iterate smaller side dp[i], O(1) lookup in dp[j]
      for (let si = 0; si < splitsDirect.length; si++) {
        const i = splitsDirect[si][0];
        const j = splitsDirect[si][1];
        const intI = this._intKeys[i];
        const fnumsI = this._fracNums[i];
        const fdensI = this._fracDens[i];
        const frefsI = this._fracRefs[i];
        const intsJ = this.ints[j];
        const fracsJ = this.fracs[j];

        for (let pi = 0; pi < preimages.length; pi++) {
          const t = preimages[pi][0];
          const uops = preimages[pi][1];

          if (isIntVal(t)) {
            const res = typeof t === "number"
              ? this._directSplitIntTarget(t, i, j, intI, intsJ, fracsJ)
              : this._directSplitBigIntTarget(t, i, j, intI, intsJ, fracsJ);
            if (res !== null) {
              return TchislaSolver._wrapUnary(res, uops);
            }
          } else {
            for (let xi = 0; xi < intI.length; xi++) {
              const x = intI[xi];
              const cands = this._inverseCandidatesForX(t, x);
              for (let ci = 0; ci < cands.length; ci++) {
                const y = cands[ci][2];
                if (this._hasInDp(j, y)) {
                  return TchislaSolver._wrapUnary(
                    this._buildBinExpr(cands[ci][0], cands[ci][1], i, x, j, this._reconstructVal(j, y)),
                    uops
                  );
                }
              }
            }
          }

          for (let fi = 0; fi < fnumsI.length; fi++) {
            const x = [fnumsI[fi], fdensI[fi]];
            const xRef = frefsI[fi];
            const cands = this._inverseCandidatesForX(t, x);
            for (let ci = 0; ci < cands.length; ci++) {
              const y = cands[ci][2];
              if (this._hasInDp(j, y)) {
                return TchislaSolver._wrapUnary(
                  this._buildBinExpr(cands[ci][0], cands[ci][1], i, xRef, j, this._reconstructVal(j, y)),
                  uops
                );
              }
            }
          }
        }
      }

      // Recursive splits: iterate dp[i] (i <= builtK), recurse on dp[j] (j > builtK)
      splitsRecurse.sort(
        (a, b) =>
          (this._intKeys[a[0]].length + this._fracNums[a[0]].length) -
          (this._intKeys[b[0]].length + this._fracNums[b[0]].length)
      );
      const subSqrtDepth = Math.max(1, sqDepth - 1);
      const tMag = BigInt(isIntVal(target) ? target : target[0]);
      const mvB = BigInt(this.cfg.maxVal);
      const mdB = BigInt(this.cfg.maxDen);
      const subMaxNumB = mvB * mvB > tMag * mvB ? mvB * mvB : tMag * mvB;
      const subMaxDenB = mdB * mdB;

      for (let si = 0; si < splitsRecurse.length; si++) {
        const i = splitsRecurse[si][0];
        const j = splitsRecurse[si][1];
        const intI = this._intKeys[i];
        const fnumsI = this._fracNums[i];
        const fdensI = this._fracDens[i];
        const frefsI = this._fracRefs[i];

        for (let pi = 0; pi < preimages.length; pi++) {
          const t = preimages[pi][0];
          const uops = preimages[pi][1];

          for (let xi = 0; xi < intI.length; xi++) {
            const x = intI[xi];
            const wc = this._checkWildcards(t, x, i, j);
            if (wc !== null) {
              return TchislaSolver._wrapUnary(wc, uops);
            }
            const cands = this._inverseCandidatesForX(t, x);
            for (let ci = 0; ci < cands.length; ci++) {
              const y = cands[ci][2];
              if (isIntVal(y)) {
                if (BigInt(y) > subMaxNumB) continue;
              } else if (BigInt(y[0]) > subMaxNumB || BigInt(y[1]) > subMaxDenB) {
                continue;
              }
              const yt = this._searchTarget(y, j, failed, subSqrtDepth);
              if (yt !== null) {
                return TchislaSolver._wrapUnary(
                  this._buildBinExpr(cands[ci][0], cands[ci][1], i, x, j, yt),
                  uops
                );
              }
            }
          }

          for (let fi = 0; fi < fnumsI.length; fi++) {
            const x = [fnumsI[fi], fdensI[fi]];
            const xRef = frefsI[fi];
            const cands = this._inverseCandidatesForX(t, x);
            for (let ci = 0; ci < cands.length; ci++) {
              const y = cands[ci][2];
              if (isIntVal(y)) {
                if (BigInt(y) > subMaxNumB) continue;
              } else if (BigInt(y[0]) > subMaxNumB || BigInt(y[1]) > subMaxDenB) {
                continue;
              }
              const yt = this._searchTarget(y, j, failed, subSqrtDepth);
              if (yt !== null) {
                return TchislaSolver._wrapUnary(
                  this._buildBinExpr(cands[ci][0], cands[ci][1], i, xRef, j, yt),
                  uops
                );
              }
            }
          }
        }
      }

      failed.add(key);
      return null;
    }

    _directSplitIntTarget(t, i, j, intI, intsJ, fracsJ) {
      const total = i + j;
      const maxVal = this.cfg.maxVal;
      const maxDen = this.cfg.maxDen;
      const canPack = this._canPackFrac;
      const stride = this._fracStride;

      // Pass 1: pure integer (+, -, *, /)
      for (let xi = 0; xi < intI.length; xi++) {
        const x = intI[xi];
        if (t >= x) {
          const y = t - x;
          if (y <= maxVal && intsJ.has(y)) {
            return new ExprTree("+", {
              left: this.reconstruct(i, x),
              right: this.reconstruct(j, y),
              digitCount: total,
            });
          }
        }
        if (x >= t) {
          const y = x - t;
          if (intsJ.has(y)) {
            return new ExprTree("-", {
              left: this.reconstruct(i, x),
              right: this.reconstruct(j, y),
              digitCount: total,
            });
          }
        }
        if (t <= maxVal) {
          const ySum = t + x;
          if (ySum <= maxVal && intsJ.has(ySum)) {
            return new ExprTree("-", {
              left: this.reconstruct(j, ySum),
              right: this.reconstruct(i, x),
              digitCount: total,
            });
          }
        }
        if (x > 0) {
          if (t % x === 0) {
            const y = t / x;
            if (y <= maxVal && intsJ.has(y)) {
              return new ExprTree("*", {
                left: this.reconstruct(i, x),
                right: this.reconstruct(j, y),
                digitCount: total,
              });
            }
          }
          if (t <= maxVal) {
            const yMul = t * x;
            if (yMul <= maxVal && intsJ.has(yMul)) {
              return new ExprTree("/", {
                left: this.reconstruct(j, yMul),
                right: this.reconstruct(i, x),
                digitCount: total,
              });
            }
          }
          if (t > 0 && x % t === 0) {
            const y = x / t;
            if (intsJ.has(y)) {
              return new ExprTree("/", {
                left: this.reconstruct(i, x),
                right: this.reconstruct(j, y),
                digitCount: total,
              });
            }
          }
        }
      }

      // Pass 2: fractional y for (x * y = t) and (x / y = t)
      if (fracsJ.size > 0 && t > 0) {
        for (let xi = 0; xi < intI.length; xi++) {
          const x = intI[xi];
          if (x > 0) {
            if (t % x !== 0) {
              const g = gcdNum(t, x);
              const fn = t / g;
              const fd = x / g;
              if (fn <= maxVal && fd <= maxDen) {
                const fkey = canPack ? fn * stride + fd : fn + "/" + fd;
                if (fracsJ.has(fkey)) {
                  return new ExprTree("*", {
                    left: this.reconstruct(i, x),
                    right: this.reconstruct(j, canPack ? -fkey : fkey),
                    digitCount: total,
                  });
                }
              }
            }
            if (x % t !== 0) {
              const g = gcdNum(x, t);
              const fn = x / g;
              const fd = t / g;
              if (fn <= maxVal && fd <= maxDen) {
                const fkey = canPack ? fn * stride + fd : fn + "/" + fd;
                if (fracsJ.has(fkey)) {
                  return new ExprTree("/", {
                    left: this.reconstruct(i, x),
                    right: this.reconstruct(j, canPack ? -fkey : fkey),
                    digitCount: total,
                  });
                }
              }
            }
          }
        }
      }

      // Pass 3: wildcards (t == 0 or t == 1) and powers (^)
      const allowPow = this.cfg.allowPow;
      if (t <= 1) {
        for (let xi = 0; xi < intI.length; xi++) {
          const x = intI[xi];
          const wc = this._checkWildcards(t, x, i, j);
          if (wc !== null) return wc;
          if (allowPow && t === 1 && x >= 2 && intsJ.has(0)) {
            return new ExprTree("^", {
              left: this.reconstruct(i, x),
              right: this.reconstruct(j, 0),
              digitCount: total,
            });
          }
        }
      }

      if (allowPow && t > 0) {
        const cfg = this.cfg;
        const maxExpDen = Math.min(cfg.maxDen, 64);
        const lt = t > 1 ? Math.log(t) : 0;
        const tBitsMinus1 = bitLengthNum(t) - 1;

        for (let xi = 0; xi < intI.length; xi++) {
          const x = intI[xi];
          // Case 1: x ^ y = t (x >= 2, t >= 2)
          if (x >= 2 && t >= 2) {
            const r = lt / Math.log(x);
            const kInt = Math.round(r);
            if (kInt >= 1 && Math.abs(r - kInt) < 1e-9) {
              if (intsJ.has(kInt) && TchislaSolver._verifyPow(x, kInt, t, false)) {
                return new ExprTree("^", {
                  left: this.reconstruct(i, x),
                  right: this.reconstruct(j, kInt),
                  digitCount: total,
                });
              }
            } else if (cfg.allowFracExp && fracsJ.size > 0 && r < 1e6) {
              const fr = limitDenominator(r, maxExpDen);
              if (fr !== null && fr[0] > 0 && fr[1] > 1) {
                const fn = fr[0];
                const fd = fr[1];
                if (fn <= maxVal && fd <= maxDen) {
                  const fkey = canPack ? fn * stride + fd : fn + "/" + fd;
                  if (fracsJ.has(fkey) && TchislaSolver._verifyPow(x, fr, t, false)) {
                    return new ExprTree("^", {
                      left: this.reconstruct(i, x),
                      right: this.reconstruct(j, canPack ? -fkey : fkey),
                      digitCount: total,
                    });
                  }
                }
              }
            }
          }

          // Case 2: y ^ x = t
          if (x === 1) {
            if (t <= maxVal && intsJ.has(t)) {
              return new ExprTree("^", {
                left: this.reconstruct(j, t),
                right: this.reconstruct(i, 1),
                digitCount: total,
              });
            }
            if (cfg.allowUnaryMinus && t > 1 && t <= maxDen) {
              const fkey = canPack ? stride + t : "1/" + t;
              if (fracsJ.has(fkey)) {
                return this._buildBinExpr("^-", false, i, 1, j, this.reconstruct(j, canPack ? -fkey : fkey));
              }
            }
          } else if (x >= 2 && t >= 2) {
            if (tBitsMinus1 >= x) {
              const rt = exactIrootNum(t, x);
              if (rt >= 2) {
                if (intsJ.has(rt)) {
                  return new ExprTree("^", {
                    left: this.reconstruct(j, rt),
                    right: this.reconstruct(i, x),
                    digitCount: total,
                  });
                }
                if (cfg.allowUnaryMinus && rt <= maxDen) {
                  const fkey = canPack ? stride + rt : "1/" + rt;
                  if (fracsJ.has(fkey)) {
                    return this._buildBinExpr("^-", false, i, x, j, this.reconstruct(j, canPack ? -fkey : fkey));
                  }
                }
              }
            }
          }
        }
      }

      return null;
    }

    _directSplitBigIntTarget(t, i, j, intI, intsJ, fracsJ) {
      // t > MAX_SAFE_INTEGER (BigInt); DP values in intsJ/fracsJ are <= maxVal <= MAX_SAFE
      const total = i + j;
      const maxValB = BigInt(this.cfg.maxVal);
      const maxDenB = BigInt(this.cfg.maxDen);
      const canPack = this._canPackFrac;
      const stride = this._fracStride;

      for (let xi = 0; xi < intI.length; xi++) {
        const x = intI[xi];
        const xB = BigInt(x);
        // x + y = t => y = t - x
        const diff = t - xB;
        if (diff >= 0n && diff <= maxValB) {
          const yNum = Number(diff);
          if (intsJ.has(yNum)) {
            return new ExprTree("+", {
              left: this.reconstruct(i, x),
              right: this.reconstruct(j, yNum),
              digitCount: total,
            });
          }
        }
        // x * y = t => y = t / x
        if (x > 0) {
          if (t % xB === 0n) {
            const q = t / xB;
            if (q <= maxValB) {
              const yNum = Number(q);
              if (intsJ.has(yNum)) {
                return new ExprTree("*", {
                  left: this.reconstruct(i, x),
                  right: this.reconstruct(j, yNum),
                  digitCount: total,
                });
              }
            }
          } else if (fracsJ.size > 0) {
            const g = gcdBig(t, xB);
            const fnB = t / g;
            const fdB = xB / g;
            if (fnB <= maxValB && fdB <= maxDenB) {
              const fn = Number(fnB);
              const fd = Number(fdB);
              const fkey = canPack ? fn * stride + fd : fn + "/" + fd;
              if (fracsJ.has(fkey)) {
                return new ExprTree("*", {
                  left: this.reconstruct(i, x),
                  right: this.reconstruct(j, canPack ? -fkey : fkey),
                  digitCount: total,
                });
              }
            }
          }
        }
      }

      if (this.cfg.allowPow) {
        const cfg = this.cfg;
        const maxExpDen = Math.min(cfg.maxDen, 64);
        const lt = intLog(t);
        const tBitsMinus1 = bitLengthBig(t) - 1;
        for (let xi = 0; xi < intI.length; xi++) {
          const x = intI[xi];
          if (x >= 2) {
            const r = lt / Math.log(x);
            const kInt = Math.round(r);
            if (kInt >= 1 && Math.abs(r - kInt) < 1e-9) {
              if (intsJ.has(kInt) && TchislaSolver._verifyPow(x, kInt, t, false)) {
                return new ExprTree("^", {
                  left: this.reconstruct(i, x),
                  right: this.reconstruct(j, kInt),
                  digitCount: total,
                });
              }
            } else if (cfg.allowFracExp && fracsJ.size > 0 && r < 1e6) {
              const fr = limitDenominator(r, maxExpDen);
              if (fr !== null && fr[0] > 0 && fr[1] > 1) {
                const fn = fr[0];
                const fd = fr[1];
                if (fn <= cfg.maxVal && fd <= cfg.maxDen) {
                  const fkey = canPack ? fn * stride + fd : fn + "/" + fd;
                  if (fracsJ.has(fkey) && TchislaSolver._verifyPow(x, fr, t, false)) {
                    return new ExprTree("^", {
                      left: this.reconstruct(i, x),
                      right: this.reconstruct(j, canPack ? -fkey : fkey),
                      digitCount: total,
                    });
                  }
                }
              }
            }

            if (tBitsMinus1 >= x) {
              const rtB = exactIrootBig(t, x);
              if (rtB >= 2n && rtB <= maxValB) {
                const rt = Number(rtB);
                if (intsJ.has(rt)) {
                  return new ExprTree("^", {
                    left: this.reconstruct(j, rt),
                    right: this.reconstruct(i, x),
                    digitCount: total,
                  });
                }
                if (cfg.allowUnaryMinus && rt <= cfg.maxDen) {
                  const fkey = canPack ? stride + rt : "1/" + rt;
                  if (fracsJ.has(fkey)) {
                    return this._buildBinExpr("^-", false, i, x, j, this.reconstruct(j, canPack ? -fkey : fkey));
                  }
                }
              }
            }
          }
        }
      }

      return null;
    }

    // ------------------------------------------------------------------
    // Public solving APIs
    // ------------------------------------------------------------------

    _ensureDpForN(n) {
      if (this.builtK === 0) {
        this._buildNextLevel();
      }
      if (n === 1) return;

      const minNeeded = Math.floor((n + 1) / 2);
      const hardLimit = this.cfg.maxDpStatesHard;
      while (this.builtK < minNeeded) {
        if (this._deadline !== null && nowMs() > this._deadline) {
          throw new SearchTimeout();
        }
        const curSize = this.ints[this.builtK].size + this.fracs[this.builtK].size;
        if (curSize > hardLimit) break;
        this._buildNextLevel();
      }

      const normalCap = Math.min(n - 1, this.cfg.maxDpLevel);
      while (this.builtK < normalCap) {
        if (this._deadline !== null && nowMs() > this._deadline) {
          throw new SearchTimeout();
        }
        const curSize = this.ints[this.builtK].size + this.fracs[this.builtK].size;
        if (curSize > this.cfg.dpBuildLimit) break;
        this._buildNextLevel();
      }

      const adaptiveCap = Math.min(n - 1, this.cfg.maxDpLevel + 2);
      const threshold = this.cfg.adaptiveDpThreshold;
      while (this.builtK < adaptiveCap) {
        if (this._deadline !== null && nowMs() > this._deadline) {
          throw new SearchTimeout();
        }
        const curSize = this.ints[this.builtK].size + this.fracs[this.builtK].size;
        if (curSize > threshold) break;
        this._buildNextLevel();
      }
    }

    _verifySolution(expr, target, n) {
      const targetB = BigInt(target);
      const val = expr.evaluate();
      if (val.den !== 1n || val.num !== targetB) {
        throw new Error(
          "Verification failed: " + expr.format(false) + " == " + val.num + "/" + val.den + " != " + targetB
        );
      }
      if (expr.digitCount !== n) {
        throw new Error("Digit count mismatch: " + expr.digitCount + " != " + n);
      }
      const formatted = expr.format(false);
      const digitTokens = formatted.match(/\d+/g) || [];
      let totalDigits = 0;
      for (let i = 0; i < digitTokens.length; i++) {
        const tok = digitTokens[i];
        if (tok.length > 1 && tok[0] === "0") {
          throw new Error("Leading zero in solution: " + formatted);
        }
        if (!this.cfg.allowConcat && tok.length > 1) {
          throw new Error("Disallowed concatenation in solution: " + formatted);
        }
        totalDigits += tok.length;
        for (let j = 0; j < tok.length; j++) {
          if (!this.digitChars.has(tok[j])) {
            throw new Error("Disallowed digit '" + tok[j] + "' in solution: " + formatted);
          }
        }
      }
      if (totalDigits !== n) {
        throw new Error("Digits verification failed: " + formatted + " has " + totalDigits + " != " + n);
      }
      if (!this.cfg.allowPow && formatted.indexOf("^") !== -1) {
        throw new Error("Disallowed ^ in solution: " + formatted);
      }
      if (!this.cfg.allowFact && formatted.indexOf("!") !== -1) {
        throw new Error("Disallowed ! in solution: " + formatted);
      }
      if (!this.cfg.allowSqrt && formatted.indexOf("√") !== -1) {
        throw new Error("Disallowed √ in solution: " + formatted);
      }
    }

    solveExact(target, n, opts) {
      const o = opts || {};
      const verify = o.verify !== undefined ? o.verify : true;
      const timeout = o.timeout !== undefined ? o.timeout : null;

      if (n < 1) return null;
      const tNorm = normInt(typeof target === "bigint" ? target : BigInt(target));

      const prevDeadline = this._deadline;
      if (timeout !== null && timeout > 0) {
        const newDl = nowMs() + timeout * 1000;
        this._deadline = prevDeadline !== null ? Math.min(prevDeadline, newDl) : newDl;
      }

      let expr = null;
      try {
        this._ensureDpForN(n);
        const failed = new Set();

        const isNonNeg = typeof tNorm === "number" ? tNorm >= 0 : tNorm >= 0n;
        if (isNonNeg) {
          expr = this._searchTarget(tNorm, n, failed, 2);
        } else {
          const absT = typeof tNorm === "number" ? -tNorm : normNonNegInt(-tNorm);
          const pos = this._searchTarget(absT, n, failed, 2);
          expr = pos !== null ? pos.negated(this.cfg.allowUnaryMinus) : null;
          if (expr === null && !this.cfg.allowUnaryMinus) {
            expr = this._searchNegativeBySub(tNorm, n);
          }
        }
      } finally {
        this._deadline = prevDeadline;
      }

      if (expr !== null && verify) {
        this._verifySolution(expr, tNorm, n);
      }
      return expr;
    }

    _searchNegativeBySub(target, n) {
      const absT = typeof target === "number" ? -target : normNonNegInt(-target);
      const failed = new Set();
      for (let i = 1; i < n; i++) {
        const j = n - i;
        if (i <= this.builtK) {
          const intI = this._intKeys[i];
          for (let xi = 0; xi < intI.length; xi++) {
            const x = intI[xi];
            const yt = this._searchTarget(intAdd(x, absT), j, failed, 2);
            if (yt !== null) {
              return new ExprTree("-", {
                left: this.reconstruct(i, x),
                right: yt,
                digitCount: n,
              });
            }
          }
        }
      }
      return null;
    }

    solveMin(target, opts) {
      const o = opts || {};
      const maxN = o.maxN !== undefined ? o.maxN : (o.max_n !== undefined ? o.max_n : 8);
      const minN = o.minN !== undefined ? o.minN : (o.min_n !== undefined ? o.min_n : 1);
      const verify = o.verify !== undefined ? o.verify : true;
      const timeout = o.timeout !== undefined ? o.timeout : null;

      const prevDeadline = this._deadline;
      if (timeout !== null && timeout > 0) {
        const newDl = nowMs() + timeout * 1000;
        this._deadline = prevDeadline !== null ? Math.min(prevDeadline, newDl) : newDl;
      }

      try {
        for (let n = minN; n <= maxN; n++) {
          const expr = this.solveExact(target, n, { verify });
          if (expr !== null) {
            return { k: n, expr };
          }
        }
        return null;
      } finally {
        this._deadline = prevDeadline;
      }
    }

    stats() {
      const out = [];
      for (let k = 1; k <= this.builtK; k++) {
        out.push([k, this.ints[k].size, this.fracs[k].size]);
      }
      return out;
    }
  }

  // ------------------------------------------------------------------
  // AllSolutionsSolver: hypergraph DP + multi-solution MITM with
  // algebraic equivalence deduplication (canonicalKey)
  // ------------------------------------------------------------------

  function sameHyperedge(a, b) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if (a[i] !== b[i]) return false;
    }
    return true;
  }

  class AllSolutionsSolver extends TchislaSolver {
    constructor(config) {
      super(config);
      this._hasSubInt = [new Set()];
      this._reconCache = new Map();
      this._maxEdgesPerVal = 48;
      this._subMaxForms = 24;
    }

    _appendEdge(map, key, node) {
      let list = map.get(key);
      if (list === undefined) {
        map.set(key, [node]);
        return true;
      }
      if (list.length >= this._maxEdgesPerVal) return false;
      for (let i = 0; i < list.length; i++) {
        if (sameHyperedge(list[i], node)) return false;
      }
      list.push(node);
      return false;
    }

    _applyUnaryClosure(k, newInts, newFracNums, newFracDens) {
      const cfg = this.cfg;
      const allowFact = cfg.allowFact;
      const allowSqrt = cfg.allowSqrt;
      if (!allowFact && !allowSqrt) return;

      const intsK = this.ints[k];
      const fracsK = this.fracs[k];
      const dedup = cfg.dedupAcrossLevels;
      const seenIntsPrev = this._seenInts;
      const seenFracsPrev = this._seenFracs;
      const effMaxFact = this.effMaxFact;
      const factTable = this.factTable;
      const canPack = this._canPackFrac;
      const stride = this._fracStride;

      const qi = newInts.slice();
      let idx = 0;
      while (idx < qi.length) {
        const v = qi[idx++];

        if (allowFact && v <= effMaxFact && (v === 0 || v >= 3)) {
          const fv = factTable[v];
          if (!dedup || !seenIntsPrev.has(fv)) {
            if (this._appendEdge(intsK, fv, ["!", v])) {
              qi.push(fv);
            }
          }
        }

        if (allowSqrt && v >= 4) {
          const r = isqrtNum(v);
          if (r * r === v) {
            if (!dedup || !seenIntsPrev.has(r)) {
              if (this._appendEdge(intsK, r, ["S", v])) {
                qi.push(r);
              }
            }
          }
        }
      }

      if (allowSqrt && newFracNums.length > 0) {
        const qfn = newFracNums.slice();
        const qfd = newFracDens.slice();
        let fidx = 0;
        while (fidx < qfn.length) {
          const fn = qfn[fidx];
          const fd = qfd[fidx];
          fidx += 1;
          const rn = isqrtNum(fn);
          if (rn * rn === fn) {
            const rd = isqrtNum(fd);
            if (rd * rd === fd) {
              const nkey = canPack ? rn * stride + rd : rn + "/" + rd;
              if (!dedup || !seenFracsPrev.has(nkey)) {
                const childRef = canPack ? -(fn * stride + fd) : fn + "/" + fd;
                if (this._appendEdge(fracsK, nkey, ["S", childRef])) {
                  qfn.push(rn);
                  qfd.push(rd);
                }
              }
            }
          }
        }
      }
    }

    _buildNextLevel() {
      const k = this.builtK + 1;
      const cfg = this.cfg;
      const dedup = cfg.dedupAcrossLevels;
      const maxVal = cfg.maxVal;
      const maxDen = cfg.maxDen;
      const allowPow = cfg.allowPow;
      const allowFracExp = cfg.allowFracExp;
      const allowUnaryMinus = cfg.allowUnaryMinus;
      const allowSqrt = cfg.allowSqrt;
      const canPack = this._canPackFrac;
      const stride = this._fracStride;

      const intsK = new Map();
      const fracsK = new Map();
      const hasSubK = new Set();
      this.ints.push(intsK);
      this.fracs.push(fracsK);
      this._hasSubInt.push(hasSubK);

      const seenIntsPrev = this._seenInts;
      const seenFracsPrev = this._seenFracs;

      const newInts = [];
      const newFracNums = [];
      const newFracDens = [];

      const addInt = (v, node) => {
        if (v >= 0 && v <= maxVal && (!dedup || !seenIntsPrev.has(v))) {
          if (node[0] === "-") hasSubK.add(v);
          if (this._appendEdge(intsK, v, node)) {
            newInts.push(v);
          }
        }
      };

      const addFrac = (num, den, node) => {
        if (num <= maxVal && den <= maxDen) {
          const fkey = canPack ? num * stride + den : num + "/" + den;
          if (!dedup || !seenFracsPrev.has(fkey)) {
            if (this._appendEdge(fracsK, fkey, node)) {
              newFracNums.push(num);
              newFracDens.push(den);
            }
          }
        }
      };

      // 1. Concatenated numbers of length k
      const concats = this._iterConcatValues(k);
      for (let ci = 0; ci < concats.length; ci++) {
        const cval = concats[ci];
        addInt(cval, ["C", cval, k]);
      }

      const maxValBits = this.maxValBits;
      const maxDenBits = this.maxDenBits;
      const maxBaseVal = this.maxBaseVal;
      const maxBaseDen = this.maxBaseDen;

      // 2. Combine dp[i] and dp[j] with i + j == k, i <= j
      const halfK = Math.floor(k / 2);
      for (let i = 1; i <= halfK; i++) {
        const j = k - i;
        const same = i === j;
        const ilist = this._intKeys[i];
        const jlist = this._intKeys[j];
        const fnumsI = this._fracNums[i];
        const fdensI = this._fracDens[i];
        const frefsI = this._fracRefs[i];
        const fnumsJ = this._fracNums[j];
        const fdensJ = this._fracDens[j];
        const frefsJ = this._fracRefs[j];
        const hasSubI = this._hasSubInt[i];
        const hasSubJ = this._hasSubInt[j];

        // --- (A) int x int ---
        if (same) {
          const nI = ilist.length;
          for (let idxA = 0; idxA < nI; idxA++) {
            if ((idxA & 63) === 0) this._checkDeadline();
            const a = ilist[idxA];
            const aIsSub = hasSubI.has(a);

            const s0 = a + a;
            if (s0 <= maxVal) addInt(s0, ["+", i, a, i, a]);
            addInt(0, ["-", i, a, i, a]);
            const p0 = a * a;
            if (p0 <= maxVal) addInt(p0, ["*", i, a, i, a]);
            if (a > 0) {
              addInt(1, ["/", i, a, i, a]);
              if (allowPow) {
                TchislaSolver._addIntIntPow(
                  a, a, i, i, addInt, addFrac,
                  maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
                  allowUnaryMinus, allowSqrt, aIsSub
                );
              }
            }

            for (let idxB = idxA + 1; idxB < nI; idxB++) {
              const b = ilist[idxB];
              const s = a + b;
              if (s <= maxVal) addInt(s, ["+", i, a, i, b]);
              if (a >= b) {
                addInt(a - b, ["-", i, a, i, b]);
              } else {
                addInt(b - a, ["-", i, b, i, a]);
              }
              const p = a * b;
              if (p <= maxVal) addInt(p, ["*", i, a, i, b]);
              if (b > 0) {
                if (a === 0) {
                  addInt(0, ["/", i, 0, i, b]);
                } else if (a % b === 0) {
                  addInt(a / b, ["/", i, a, i, b]);
                } else {
                  const g = gcdNum(a, b);
                  addFrac(a / g, b / g, ["/", i, a, i, b]);
                }
              }
              if (a > 0) {
                if (b === 0) {
                  addInt(0, ["/", i, 0, i, a]);
                } else if (b % a === 0) {
                  addInt(b / a, ["/", i, b, i, a]);
                } else {
                  const g = gcdNum(b, a);
                  addFrac(b / g, a / g, ["/", i, b, i, a]);
                }
              }
              if (allowPow) {
                const bIsSub = hasSubI.has(b);
                TchislaSolver._addIntIntPow(
                  a, b, i, i, addInt, addFrac,
                  maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
                  allowUnaryMinus, allowSqrt, bIsSub
                );
                TchislaSolver._addIntIntPow(
                  b, a, i, i, addInt, addFrac,
                  maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
                  allowUnaryMinus, allowSqrt, aIsSub
                );
              }
            }
          }
        } else {
          const nI = ilist.length;
          const nJ = jlist.length;
          for (let idxA = 0; idxA < nI; idxA++) {
            if ((idxA & 63) === 0) this._checkDeadline();
            const a = ilist[idxA];
            const aIsSub = hasSubI.has(a);
            for (let idxB = 0; idxB < nJ; idxB++) {
              const b = jlist[idxB];
              const s = a + b;
              if (s <= maxVal) addInt(s, ["+", i, a, j, b]);
              if (a >= b) {
                addInt(a - b, ["-", i, a, j, b]);
              } else {
                addInt(b - a, ["-", j, b, i, a]);
              }
              const p = a * b;
              if (p <= maxVal) addInt(p, ["*", i, a, j, b]);
              if (b > 0) {
                if (a === 0) {
                  addInt(0, ["/", i, 0, j, b]);
                } else if (a % b === 0) {
                  addInt(a / b, ["/", i, a, j, b]);
                } else {
                  const g = gcdNum(a, b);
                  addFrac(a / g, b / g, ["/", i, a, j, b]);
                }
              }
              if (a > 0) {
                if (b === 0) {
                  addInt(0, ["/", j, 0, i, a]);
                } else if (b % a === 0) {
                  addInt(b / a, ["/", j, b, i, a]);
                } else {
                  const g = gcdNum(b, a);
                  addFrac(b / g, a / g, ["/", j, b, i, a]);
                }
              }
              if (allowPow) {
                const bIsSub = hasSubJ.has(b);
                TchislaSolver._addIntIntPow(
                  a, b, i, j, addInt, addFrac,
                  maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
                  allowUnaryMinus, allowSqrt, bIsSub
                );
                TchislaSolver._addIntIntPow(
                  b, a, j, i, addInt, addFrac,
                  maxValBits, maxDenBits, maxBaseVal, maxBaseDen,
                  allowUnaryMinus, allowSqrt, aIsSub
                );
              }
            }
          }
        }

        // --- (B) int x frac ---
        const pairsIF = [[i, ilist, j, fnumsJ, fdensJ, frefsJ]];
        if (!same) {
          pairsIF.push([j, jlist, i, fnumsI, fdensI, frefsI]);
        }
        for (let pi = 0; pi < pairsIF.length; pi++) {
          const ki = pairsIF[pi][0];
          const kInts = pairsIF[pi][1];
          const kf = pairsIF[pi][2];
          const kFnums = pairsIF[pi][3];
          const kFdens = pairsIF[pi][4];
          const kFrefs = pairsIF[pi][5];
          const nInts = kInts.length;
          const nFracs = kFnums.length;
          if (nInts === 0 || nFracs === 0) continue;

          for (let ai = 0; ai < nInts; ai++) {
            if ((ai & 63) === 0) this._checkDeadline();
            const a = kInts[ai];
            if (a === 0) {
              for (let fi = 0; fi < nFracs; fi++) {
                const fn = kFnums[fi];
                const fd = kFdens[fi];
                const fref = kFrefs[fi];
                addFrac(fn, fd, ["+", ki, 0, kf, fref]);
                addInt(0, ["*", ki, 0, kf, fref]);
                addInt(0, ["/", ki, 0, kf, fref]);
                if (allowPow) {
                  addInt(1, ["^", kf, fref, ki, 0]);
                  if (allowFracExp) addInt(0, ["^", ki, 0, kf, fref]);
                }
              }
              continue;
            }
            for (let fi = 0; fi < nFracs; fi++) {
              const fn = kFnums[fi];
              const fd = kFdens[fi];
              const fref = kFrefs[fi];

              const afd = a * fd;
              if (afd <= MAX_SAFE - fn) {
                addFrac(afd + fn, fd, ["+", ki, a, kf, fref]);
                if (afd >= fn) {
                  addFrac(afd - fn, fd, ["-", ki, a, kf, fref]);
                } else {
                  addFrac(fn - afd, fd, ["-", kf, fref, ki, a]);
                }
              } else {
                const afdB = BigInt(a) * BigInt(fd);
                const fnB = BigInt(fn);
                const maxValB = BigInt(maxVal);
                const sumB = afdB + fnB;
                if (sumB <= maxValB) addFrac(Number(sumB), fd, ["+", ki, a, kf, fref]);
                if (afdB >= fnB) {
                  const diffB = afdB - fnB;
                  if (diffB <= maxValB) addFrac(Number(diffB), fd, ["-", ki, a, kf, fref]);
                } else {
                  const diffB = fnB - afdB;
                  if (diffB <= maxValB) addFrac(Number(diffB), fd, ["-", kf, fref, ki, a]);
                }
              }

              const g1 = gcdNum(a, fd);
              if (g1 === fd) {
                addInt((a / fd) * fn, ["*", ki, a, kf, fref]);
              } else {
                addFrac((a / g1) * fn, fd / g1, ["*", ki, a, kf, fref]);
              }

              const g2 = gcdNum(a, fn);
              if (g2 === fn) {
                addInt((a / fn) * fd, ["/", ki, a, kf, fref]);
              } else {
                addFrac((a / g2) * fd, fn / g2, ["/", ki, a, kf, fref]);
              }

              const g3 = gcdNum(fn, a);
              addFrac(fn / g3, fd * (a / g3), ["/", kf, fref, ki, a]);

              if (allowPow) {
                if (a === 1) {
                  addFrac(fn, fd, ["^", kf, fref, ki, 1]);
                } else if (a <= maxDenBits && fd <= maxBaseDen[a] && fn <= maxBaseVal[a]) {
                  addFrac(Math.pow(fn, a), Math.pow(fd, a), ["^", kf, fref, ki, a]);
                }
                if (allowUnaryMinus) {
                  if (a === 1) {
                    if (fn === 1) addInt(fd, ["^-", kf, fref, ki, 1]);
                    else addFrac(fd, fn, ["^-", kf, fref, ki, 1]);
                  } else if (a <= maxValBits && fd <= maxBaseVal[a]) {
                    if (fn === 1) addInt(Math.pow(fd, a), ["^-", kf, fref, ki, a]);
                    else if (a <= maxDenBits && fn <= maxBaseDen[a]) {
                      addFrac(Math.pow(fd, a), Math.pow(fn, a), ["^-", kf, fref, ki, a]);
                    }
                  }
                }
              }
            }
          }

          if (allowPow && allowFracExp) {
            const powIdx = this._intPowers[ki];
            if (powIdx.size > 0) {
              for (let fi = 0; fi < nFracs; fi++) {
                const fn = kFnums[fi];
                const fd = kFdens[fi];
                const fref = kFrefs[fi];
                const roots = powIdx.get(fd);
                if (!roots) continue;
                if (fn <= maxValBits) {
                  const mb = maxBaseVal[fn];
                  for (let ri = 0; ri < roots.length; ri += 2) {
                    const origA = roots[ri];
                    const rootA = roots[ri + 1];
                    if (rootA <= mb) addInt(Math.pow(rootA, fn), ["^", ki, origA, kf, fref]);
                  }
                }
                if (allowUnaryMinus && fn <= maxDenBits) {
                  const mb = maxBaseDen[fn];
                  for (let ri = 0; ri < roots.length; ri += 2) {
                    const origA = roots[ri];
                    const rootA = roots[ri + 1];
                    if (rootA <= mb) addFrac(1, Math.pow(rootA, fn), ["^-", ki, origA, kf, fref]);
                  }
                }
              }
            }
            if (this.ints[ki].has(1)) {
              for (let fi = 0; fi < nFracs; fi++) {
                addInt(1, ["^", ki, 1, kf, kFrefs[fi]]);
              }
            }
          }
        }

        // --- (C) frac x frac ---
        const nfI = fnumsI.length;
        const nfJ = fnumsJ.length;
        if (nfI > 0 && nfJ > 0) {
          if (same) {
            for (let idxA = 0; idxA < nfI; idxA++) {
              if ((idxA & 63) === 0) this._checkDeadline();
              const an = fnumsI[idxA];
              const ad = fdensI[idxA];
              const faRef = frefsI[idxA];
              const g2 = ad % 2 === 0 ? 2 : 1;
              if (g2 === ad) addInt(an, ["+", i, faRef, i, faRef]);
              else addFrac(an * (2 / g2), ad / g2, ["+", i, faRef, i, faRef]);
              addInt(0, ["-", i, faRef, i, faRef]);
              addInt(1, ["/", i, faRef, i, faRef]);
              if (ad * ad <= maxDen && an * an <= maxVal) {
                addFrac(an * an, ad * ad, ["*", i, faRef, i, faRef]);
              }
              for (let idxB = idxA + 1; idxB < nfI; idxB++) {
                TchislaSolver._addFracFrac(
                  an, ad, faRef,
                  fnumsI[idxB], fdensI[idxB], frefsI[idxB],
                  i, i, addInt, addFrac,
                  allowPow, allowFracExp, allowUnaryMinus,
                  maxVal, maxDen
                );
              }
            }
          } else {
            for (let idxA = 0; idxA < nfI; idxA++) {
              if ((idxA & 63) === 0) this._checkDeadline();
              const an = fnumsI[idxA];
              const ad = fdensI[idxA];
              const faRef = frefsI[idxA];
              for (let idxB = 0; idxB < nfJ; idxB++) {
                TchislaSolver._addFracFrac(
                  an, ad, faRef,
                  fnumsJ[idxB], fdensJ[idxB], frefsJ[idxB],
                  i, j, addInt, addFrac,
                  allowPow, allowFracExp, allowUnaryMinus,
                  maxVal, maxDen
                );
              }
            }
          }
        }
      }

      // 3. Unary closure (! and sqrt) over newly discovered values at level k
      this._applyUnaryClosure(k, newInts, newFracNums, newFracDens);

      // 4. Commit level k into cross-level seen sets (for levels > k)
      if (dedup) {
        for (const iv of intsK.keys()) seenIntsPrev.add(iv);
        for (const fk of fracsK.keys()) seenFracsPrev.add(fk);
      }

      // 5. Cache key lists & perfect-power index
      this._intKeys.push(Array.from(intsK.keys()));
      const fNums = [];
      const fDens = [];
      const fRefs = [];
      if (canPack) {
        for (const fkey of fracsK.keys()) {
          const fd = fkey % stride;
          const fn = (fkey - fd) / stride;
          fNums.push(fn);
          fDens.push(fd);
          fRefs.push(-fkey);
        }
      } else {
        for (const fkey of fracsK.keys()) {
          const slash = fkey.indexOf("/");
          fNums.push(Number(fkey.slice(0, slash)));
          fDens.push(Number(fkey.slice(slash + 1)));
          fRefs.push(fkey);
        }
      }
      this._fracNums.push(fNums);
      this._fracDens.push(fDens);
      this._fracRefs.push(fRefs);

      this._buildPowerIndex(k);
      this.builtK = k;
    }

    reconstruct(k, ref) {
      let list;
      if (typeof ref === "number") {
        list = ref >= 0 ? this.ints[k].get(ref) : this.fracs[k].get(-ref);
      } else if (Array.isArray(ref)) {
        list = this.fracs[k].get(this._packFracKey(ref[0], ref[1]));
      } else {
        list = this.fracs[k].get(ref);
      }
      const node = list[0];
      return this._reconstructSingleNode(k, node);
    }

    _reconstructSingleNode(k, node) {
      const tag = node[0];
      if (tag === "C") return new ExprTree("C", { value: node[1], digitCount: node[2] });
      if (tag === "!") return new ExprTree("!", { left: this.reconstruct(k, node[1]), digitCount: k });
      if (tag === "S") return new ExprTree("S", { left: this.reconstruct(k, node[1]), digitCount: k });
      if (tag === "SP") {
        let cur = new ExprTree("^", {
          left: this.reconstruct(node[2], node[3]),
          right: this.reconstruct(node[4], node[5]),
          digitCount: k,
        });
        for (let step = 0; step < node[1]; step++) {
          cur = new ExprTree("S", { left: cur, digitCount: k });
        }
        return cur;
      }
      const lt = this.reconstruct(node[1], node[2]);
      const rt = this.reconstruct(node[3], node[4]);
      if (tag === "^-") {
        let nrt = rt.negated(this.cfg.allowUnaryMinus);
        if (nrt === null) nrt = rt.negated(true);
        return new ExprTree("^", { left: lt, right: nrt, digitCount: k });
      }
      return new ExprTree(tag, { left: lt, right: rt, digitCount: k });
    }

    _valToRef(val) {
      if (typeof val === "number") return val;
      return this._packFracRef(val[0], val[1]);
    }

    reconstructAll(k, ref, maxForms, visiting) {
      const limit = maxForms || this._subMaxForms;
      const cacheKey = k + ":" + ref;
      const isDefaultCap = limit === this._subMaxForms;
      if (isDefaultCap) {
        const cached = this._reconCache.get(cacheKey);
        if (cached !== undefined) return cached;
      }

      const active = visiting || new Set();
      if (active.has(cacheKey)) return [];
      active.add(cacheKey);

      let nodes;
      if (typeof ref === "number") {
        nodes = ref >= 0 ? this.ints[k].get(ref) : this.fracs[k].get(-ref);
      } else if (Array.isArray(ref)) {
        nodes = this.fracs[k].get(this._packFracKey(ref[0], ref[1]));
      } else {
        nodes = this.fracs[k].get(ref);
      }
      if (!nodes || nodes.length === 0) {
        active.delete(cacheKey);
        return [];
      }

      const byCanon = new Map();
      const ascii = this.cfg.asciiOps;

      const addCandidate = (expr) => {
        const canon = canonicalKey(expr);
        const existing = byCanon.get(canon);
        if (existing === undefined) {
          if (byCanon.size >= limit) return false;
          byCanon.set(canon, { expr, canon, len: expr.format(ascii).length });
          return true;
        }
        const newLen = expr.format(ascii).length;
        if (newLen < existing.len) {
          existing.expr = expr;
          existing.len = newLen;
        }
        return true;
      };

      const subCap = this._subMaxForms;
      outer: for (let ni = 0; ni < nodes.length; ni++) {
        this._checkDeadline();
        const node = nodes[ni];
        const tag = node[0];

        if (tag === "C") {
          addCandidate(new ExprTree("C", { value: node[1], digitCount: node[2] }));
        } else if (tag === "!" || tag === "S") {
          const children = this.reconstructAll(k, node[1], subCap, active);
          for (let ci = 0; ci < children.length; ci++) {
            const expr = new ExprTree(tag, { left: children[ci].expr, digitCount: k });
            if (!addCandidate(expr) && byCanon.size >= limit) break outer;
          }
        } else if (tag === "SP") {
          const r = node[1];
          const lForms = this.reconstructAll(node[2], node[3], subCap, active);
          const rForms = this.reconstructAll(node[4], node[5], subCap, active);
          for (let li = 0; li < lForms.length; li++) {
            for (let ri = 0; ri < rForms.length; ri++) {
              let cur = new ExprTree("^", {
                left: lForms[li].expr,
                right: rForms[ri].expr,
                digitCount: k,
              });
              for (let step = 0; step < r; step++) {
                cur = new ExprTree("S", { left: cur, digitCount: k });
              }
              if (!addCandidate(cur) && byCanon.size >= limit) break outer;
            }
          }
        } else {
          const lForms = this.reconstructAll(node[1], node[2], subCap, active);
          const rForms = this.reconstructAll(node[3], node[4], subCap, active);
          for (let li = 0; li < lForms.length; li++) {
            for (let ri = 0; ri < rForms.length; ri++) {
              let expr;
              if (tag === "^-") {
                const nrt = rForms[ri].expr.negated(this.cfg.allowUnaryMinus);
                if (nrt === null) continue;
                expr = new ExprTree("^", { left: lForms[li].expr, right: nrt, digitCount: k });
              } else {
                expr = new ExprTree(tag, {
                  left: lForms[li].expr,
                  right: rForms[ri].expr,
                  digitCount: k,
                });
              }
              if (!addCandidate(expr) && byCanon.size >= limit) break outer;
            }
          }
        }
      }

      active.delete(cacheKey);
      const out = Array.from(byCanon.values());
      if (isDefaultCap) {
        this._reconCache.set(cacheKey, out);
      }
      return out;
    }

    _buildAllBinExprs(op, xIsLeft, ki, xRef, kj, yForms, uops, addFn) {
      const xForms = this.reconstructAll(ki, xRef, this._subMaxForms);
      const total = ki + kj;
      for (let xi = 0; xi < xForms.length; xi++) {
        const xt = xForms[xi].expr;
        for (let yi = 0; yi < yForms.length; yi++) {
          const yt = yForms[yi].expr;
          let expr;
          if (op === "^-") {
            if (xIsLeft) {
              const nyt = yt.negated(this.cfg.allowUnaryMinus);
              if (nyt === null) continue;
              expr = new ExprTree("^", { left: xt, right: nyt, digitCount: total });
            } else {
              const nxt = xt.negated(this.cfg.allowUnaryMinus);
              if (nxt === null) continue;
              expr = new ExprTree("^", { left: yt, right: nxt, digitCount: total });
            }
          } else if (xIsLeft) {
            expr = new ExprTree(op, { left: xt, right: yt, digitCount: total });
          } else {
            expr = new ExprTree(op, { left: yt, right: xt, digitCount: total });
          }
          const wrapped = uops.length > 0 ? TchislaSolver._wrapUnary(expr, uops) : expr;
          if (!addFn(wrapped)) return false;
        }
      }
      return true;
    }

    _collectDirectIntSplit(t, i, j, intI, intsJ, fracsJ, uops, addFn) {
      const same = i === j;
      const maxVal = this.cfg.maxVal;
      const maxDen = this.cfg.maxDen;
      const canPack = this._canPackFrac;
      const stride = this._fracStride;
      const subCap = this._subMaxForms;

      const emitIntPair = (op, xIsLeft, x, y) => {
        const yForms = this.reconstructAll(j, y, subCap);
        return this._buildAllBinExprs(op, xIsLeft, i, x, j, yForms, uops, addFn);
      };
      const emitFracPair = (op, xIsLeft, x, fkey) => {
        const yRef = canPack ? -fkey : fkey;
        const yForms = this.reconstructAll(j, yRef, subCap);
        return this._buildAllBinExprs(op, xIsLeft, i, x, j, yForms, uops, addFn);
      };

      // Pass 1: pure integer (+, -, *, /)
      for (let xi = 0; xi < intI.length; xi++) {
        if ((xi & 63) === 0) this._checkDeadline();
        const x = intI[xi];
        if (t >= x) {
          const y = t - x;
          if ((!same || x <= y) && y <= maxVal && intsJ.has(y)) {
            if (!emitIntPair("+", true, x, y)) return false;
          }
        }
        if (x >= t) {
          const y = x - t;
          if (intsJ.has(y)) {
            if (!emitIntPair("-", true, x, y)) return false;
          }
        }
        if (!same && t <= maxVal) {
          const ySum = t + x;
          if (ySum <= maxVal && intsJ.has(ySum)) {
            if (!emitIntPair("-", false, x, ySum)) return false;
          }
        }
        if (x > 0) {
          if (t % x === 0) {
            const y = t / x;
            if ((!same || x <= y) && y <= maxVal && intsJ.has(y)) {
              if (!emitIntPair("*", true, x, y)) return false;
            }
          }
          if (!same && t <= maxVal) {
            const yMul = t * x;
            if (yMul <= maxVal && intsJ.has(yMul)) {
              if (!emitIntPair("/", false, x, yMul)) return false;
            }
          }
          if (t > 0 && x % t === 0) {
            const y = x / t;
            if (intsJ.has(y)) {
              if (!emitIntPair("/", true, x, y)) return false;
            }
          }
        }
      }

      // Pass 2: fractional y for (x * y = t) and (x / y = t)
      if (fracsJ.size > 0 && t > 0) {
        for (let xi = 0; xi < intI.length; xi++) {
          if ((xi & 63) === 0) this._checkDeadline();
          const x = intI[xi];
          if (x > 0) {
            if (t % x !== 0) {
              const g = gcdNum(t, x);
              const fn = t / g;
              const fd = x / g;
              if (fn <= maxVal && fd <= maxDen) {
                const fkey = canPack ? fn * stride + fd : fn + "/" + fd;
                if (fracsJ.has(fkey)) {
                  if (!emitFracPair("*", true, x, fkey)) return false;
                }
              }
            }
            if (x % t !== 0) {
              const g = gcdNum(x, t);
              const fn = x / g;
              const fd = t / g;
              if (fn <= maxVal && fd <= maxDen) {
                const fkey = canPack ? fn * stride + fd : fn + "/" + fd;
                if (fracsJ.has(fkey)) {
                  if (!emitFracPair("/", true, x, fkey)) return false;
                }
              }
            }
          }
        }
      }

      // Pass 3: wildcards (t == 0 or t == 1) and powers (^)
      const allowPow = this.cfg.allowPow;
      if (t <= 1) {
        for (let xi = 0; xi < intI.length; xi++) {
          const x = intI[xi];
          const wc = this._checkWildcards(t, x, i, j);
          if (wc !== null) {
            const wrapped = uops.length > 0 ? TchislaSolver._wrapUnary(wc, uops) : wc;
            if (!addFn(wrapped)) return false;
          }
          if (allowPow && t === 1 && x >= 2 && intsJ.has(0)) {
            if (!emitIntPair("^", true, x, 0)) return false;
          }
        }
      }

      if (allowPow && t > 0) {
        const cfg = this.cfg;
        const maxExpDen = Math.min(cfg.maxDen, 64);
        const lt = t > 1 ? Math.log(t) : 0;
        const tBitsMinus1 = bitLengthNum(t) - 1;

        for (let xi = 0; xi < intI.length; xi++) {
          if ((xi & 63) === 0) this._checkDeadline();
          const x = intI[xi];
          if (x >= 2 && t >= 2) {
            const r = lt / Math.log(x);
            const kInt = Math.round(r);
            if (kInt >= 1 && Math.abs(r - kInt) < 1e-9) {
              if (intsJ.has(kInt) && TchislaSolver._verifyPow(x, kInt, t, false)) {
                if (!emitIntPair("^", true, x, kInt)) return false;
              }
            } else if (cfg.allowFracExp && fracsJ.size > 0 && r < 1e6) {
              const fr = limitDenominator(r, maxExpDen);
              if (fr !== null && fr[0] > 0 && fr[1] > 1) {
                const fn = fr[0];
                const fd = fr[1];
                if (fn <= maxVal && fd <= maxDen) {
                  const fkey = canPack ? fn * stride + fd : fn + "/" + fd;
                  if (fracsJ.has(fkey) && TchislaSolver._verifyPow(x, fr, t, false)) {
                    if (!emitFracPair("^", true, x, fkey)) return false;
                  }
                }
              }
            }
          }

          if (x === 1) {
            if (t <= maxVal && intsJ.has(t)) {
              if (!emitIntPair("^", false, 1, t)) return false;
            }
            if ((cfg.allowUnaryMinus || this._hasSubInt[i].has(1)) && t > 1 && t <= maxDen) {
              const fkey = canPack ? stride + t : "1/" + t;
              if (fracsJ.has(fkey)) {
                if (!emitFracPair("^-", false, 1, fkey)) return false;
              }
            }
          } else if (x >= 2 && t >= 2) {
            if (tBitsMinus1 >= x) {
              const rt = exactIrootNum(t, x);
              if (rt >= 2) {
                if (intsJ.has(rt)) {
                  if (!emitIntPair("^", false, x, rt)) return false;
                }
                if ((cfg.allowUnaryMinus || this._hasSubInt[i].has(x)) && rt <= maxDen) {
                  const fkey = canPack ? stride + rt : "1/" + rt;
                  if (fracsJ.has(fkey)) {
                    if (!emitFracPair("^-", false, x, fkey)) return false;
                  }
                }
              }
            }
          }
        }
      }

      return true;
    }

    _searchAllTarget(target, n, memo, sqDepth, maxForms, ctx) {
      const isTop = ctx !== null;
      if (n <= this.builtK) {
        if (!this._hasInDp(n, target)) return [];
        const ref = this._valToRef(target);
        const forms = this.reconstructAll(n, ref, maxForms);
        if (isTop) {
          for (let fi = 0; fi < forms.length; fi++) {
            if (!ctx.addTop(forms[fi].expr)) break;
          }
        }
        return forms;
      }

      this._checkDeadline();

      const memoKey = n + ":" + valKey(target);
      if (!isTop) {
        const cached = memo.get(memoKey);
        if (cached !== undefined) return cached;
      }

      const byCanon = new Map();
      const ascii = this.cfg.asciiOps;
      let hitLimit = false;

      const addLocal = (expr) => {
        if (isTop) {
          const keepGoing = ctx.addTop(expr);
          if (!keepGoing) hitLimit = true;
          return keepGoing;
        }
        const canon = canonicalKey(expr);
        const existing = byCanon.get(canon);
        if (existing === undefined) {
          if (byCanon.size >= maxForms) {
            hitLimit = true;
            return false;
          }
          byCanon.set(canon, { expr, canon, len: expr.format(ascii).length });
          return true;
        }
        const newLen = expr.format(ascii).length;
        if (newLen < existing.len) {
          existing.expr = expr;
          existing.len = newLen;
        }
        return true;
      };

      const preimages = this._unaryInverseClosure(target, sqDepth);

      // 1. Direct concatenation check
      for (let pi = 0; pi < preimages.length && !hitLimit; pi++) {
        const t = preimages[pi][0];
        const uops = preimages[pi][1];
        if (this._isValidConcat(t, n)) {
          const expr = TchislaSolver._wrapUnary(new ExprTree("C", { value: t, digitCount: n }), uops);
          addLocal(expr);
        }
      }

      // 2. Binary splits (i, j) with i + j == n, i <= j
      const splitsDirect = [];
      const splitsRecurse = [];
      const halfN = Math.floor(n / 2);
      for (let i = 1; i <= halfN; i++) {
        const j = n - i;
        if (j <= this.builtK) splitsDirect.push([i, j]);
        else if (i <= this.builtK) splitsRecurse.push([i, j]);
      }

      const subCap = this._subMaxForms;

      // Direct splits
      for (let si = 0; si < splitsDirect.length && !hitLimit; si++) {
        const i = splitsDirect[si][0];
        const j = splitsDirect[si][1];
        const intI = this._intKeys[i];
        const fnumsI = this._fracNums[i];
        const fdensI = this._fracDens[i];
        const frefsI = this._fracRefs[i];
        const intsJ = this.ints[j];
        const fracsJ = this.fracs[j];

        for (let pi = 0; pi < preimages.length && !hitLimit; pi++) {
          const t = preimages[pi][0];
          const uops = preimages[pi][1];

          if (typeof t === "number") {
            if (!this._collectDirectIntSplit(t, i, j, intI, intsJ, fracsJ, uops, addLocal)) {
              break;
            }
          } else {
            for (let xi = 0; xi < intI.length && !hitLimit; xi++) {
              if ((xi & 63) === 0) this._checkDeadline();
              const x = intI[xi];
              const cands = this._inverseCandidatesForX(t, x);
              for (let ci = 0; ci < cands.length && !hitLimit; ci++) {
                const y = cands[ci][2];
                if (this._hasInDp(j, y)) {
                  const yForms = this.reconstructAll(j, this._valToRef(y), subCap);
                  this._buildAllBinExprs(cands[ci][0], cands[ci][1], i, x, j, yForms, uops, addLocal);
                }
              }
            }
          }

          for (let fi = 0; fi < fnumsI.length && !hitLimit; fi++) {
            if ((fi & 63) === 0) this._checkDeadline();
            const x = [fnumsI[fi], fdensI[fi]];
            const xRef = frefsI[fi];
            const cands = this._inverseCandidatesForX(t, x);
            for (let ci = 0; ci < cands.length && !hitLimit; ci++) {
              const y = cands[ci][2];
              if (this._hasInDp(j, y)) {
                const yForms = this.reconstructAll(j, this._valToRef(y), subCap);
                this._buildAllBinExprs(cands[ci][0], cands[ci][1], i, xRef, j, yForms, uops, addLocal);
              }
            }
          }
        }
      }

      // Recursive splits
      splitsRecurse.sort(
        (a, b) =>
          (this._intKeys[a[0]].length + this._fracNums[a[0]].length) -
          (this._intKeys[b[0]].length + this._fracNums[b[0]].length)
      );
      const subSqrtDepth = Math.max(1, sqDepth - 1);
      const tMag = BigInt(isIntVal(target) ? target : target[0]);
      const mvB = BigInt(this.cfg.maxVal);
      const mdB = BigInt(this.cfg.maxDen);
      const subMaxNumB = mvB * mvB > tMag * mvB ? mvB * mvB : tMag * mvB;
      const subMaxDenB = mdB * mdB;

      for (let si = 0; si < splitsRecurse.length && !hitLimit; si++) {
        const i = splitsRecurse[si][0];
        const j = splitsRecurse[si][1];
        const intI = this._intKeys[i];
        const fnumsI = this._fracNums[i];
        const fdensI = this._fracDens[i];
        const frefsI = this._fracRefs[i];

        for (let pi = 0; pi < preimages.length && !hitLimit; pi++) {
          const t = preimages[pi][0];
          const uops = preimages[pi][1];

          for (let xi = 0; xi < intI.length && !hitLimit; xi++) {
            this._checkDeadline();
            const x = intI[xi];
            const wc = this._checkWildcards(t, x, i, j);
            if (wc !== null) {
              const wrapped = uops.length > 0 ? TchislaSolver._wrapUnary(wc, uops) : wc;
              if (!addLocal(wrapped)) break;
            }
            const cands = this._inverseCandidatesForX(t, x);
            for (let ci = 0; ci < cands.length && !hitLimit; ci++) {
              const y = cands[ci][2];
              if (isIntVal(y)) {
                if (BigInt(y) > subMaxNumB) continue;
              } else if (BigInt(y[0]) > subMaxNumB || BigInt(y[1]) > subMaxDenB) {
                continue;
              }
              const yForms = this._searchAllTarget(y, j, memo, subSqrtDepth, subCap, null);
              if (yForms.length > 0) {
                this._buildAllBinExprs(cands[ci][0], cands[ci][1], i, x, j, yForms, uops, addLocal);
              }
            }
          }

          for (let fi = 0; fi < fnumsI.length && !hitLimit; fi++) {
            this._checkDeadline();
            const x = [fnumsI[fi], fdensI[fi]];
            const xRef = frefsI[fi];
            const cands = this._inverseCandidatesForX(t, x);
            for (let ci = 0; ci < cands.length && !hitLimit; ci++) {
              const y = cands[ci][2];
              if (isIntVal(y)) {
                if (BigInt(y) > subMaxNumB) continue;
              } else if (BigInt(y[0]) > subMaxNumB || BigInt(y[1]) > subMaxDenB) {
                continue;
              }
              const yForms = this._searchAllTarget(y, j, memo, subSqrtDepth, subCap, null);
              if (yForms.length > 0) {
                this._buildAllBinExprs(cands[ci][0], cands[ci][1], i, xRef, j, yForms, uops, addLocal);
              }
            }
          }
        }
      }

      if (isTop) return [];
      const out = Array.from(byCanon.values());
      if (!hitLimit) {
        memo.set(memoKey, out);
      }
      return out;
    }

    solveAllExact(target, n, opts) {
      const o = opts || {};
      const verify = o.verify !== undefined ? o.verify : true;
      const timeout = o.timeout !== undefined ? o.timeout : null;
      const maxSolutions = o.maxSolutions !== undefined ? o.maxSolutions : (o.max_solutions !== undefined ? o.max_solutions : 200);
      const asciiOps = o.asciiOps !== undefined ? o.asciiOps : this.cfg.asciiOps;
      const onSolution = typeof o.onSolution === "function" ? o.onSolution : null;

      if (n < 1) {
        return { solutions: [], truncated: false, timedOut: false };
      }

      const tNorm = normInt(typeof target === "bigint" ? target : BigInt(target));
      const prevDeadline = this._deadline;
      if (timeout !== null && timeout > 0) {
        const newDl = nowMs() + timeout * 1000;
        this._deadline = prevDeadline !== null ? Math.min(prevDeadline, newDl) : newDl;
      }

      const topMap = new Map();
      const solutions = [];
      let truncated = false;
      let timedOut = false;

      const ctx = {
        addTop: (expr) => {
          if (verify) {
            this._verifySolution(expr, tNorm, n);
          }
          const canon = canonicalKey(expr);
          if (topMap.has(canon)) return true;
          if (solutions.length >= maxSolutions) {
            truncated = true;
            return false;
          }
          const formatted = expr.format(asciiOps);
          const entry = { expr, formatted, canon };
          topMap.set(canon, entry);
          solutions.push(entry);
          if (onSolution) onSolution(entry);
          return solutions.length < maxSolutions ? true : ((truncated = false), true);
        },
      };

      try {
        this._ensureDpForN(n);
        const memo = new Map();
        const isNonNeg = typeof tNorm === "number" ? tNorm >= 0 : tNorm >= 0n;

        if (isNonNeg) {
          this._searchAllTarget(tNorm, n, memo, 2, maxSolutions + 1, ctx);
        } else {
          const absT = typeof tNorm === "number" ? -tNorm : normNonNegInt(-tNorm);
          const posForms = this._searchAllTarget(absT, n, memo, 2, maxSolutions + 1, null);
          for (let i = 0; i < posForms.length; i++) {
            const neg = posForms[i].expr.negated(this.cfg.allowUnaryMinus);
            if (neg !== null && !ctx.addTop(neg)) break;
          }
          if (!truncated && !this.cfg.allowUnaryMinus) {
            for (let i = 1; i < n && !truncated; i++) {
              const j = n - i;
              if (i <= this.builtK) {
                const intI = this._intKeys[i];
                for (let xi = 0; xi < intI.length && !truncated; xi++) {
                  this._checkDeadline();
                  const x = intI[xi];
                  const yForms = this._searchAllTarget(intAdd(x, absT), j, memo, 2, this._subMaxForms, null);
                  if (yForms.length > 0) {
                    const xForms = this.reconstructAll(i, x, this._subMaxForms);
                    for (let a = 0; a < xForms.length && !truncated; a++) {
                      for (let b = 0; b < yForms.length && !truncated; b++) {
                        ctx.addTop(
                          new ExprTree("-", {
                            left: xForms[a].expr,
                            right: yForms[b].expr,
                            digitCount: n,
                          })
                        );
                      }
                    }
                  }
                }
              }
            }
          }
        }
      } catch (err) {
        if (err instanceof SearchTimeout || (err && err.name === "SearchTimeout")) {
          timedOut = true;
        } else {
          throw err;
        }
      } finally {
        this._deadline = prevDeadline;
      }

      return { solutions, truncated, timedOut };
    }
  }

  // LRU cache of TchislaSolver instances keyed by SolverConfig.cacheKey()
  class SolverCache {
    constructor(maxSize, SolverClass) {
      this._maxSize = maxSize || 36;
      this._SolverClass = SolverClass || TchislaSolver;
      this._items = new Map();
    }

    get(cfg) {
      const config = cfg instanceof SolverConfig ? cfg : new SolverConfig(cfg);
      const key = config.cacheKey();
      const existing = this._items.get(key);
      if (existing !== undefined) {
        this._items.delete(key);
        this._items.set(key, existing);
        return existing;
      }
      const solver = new this._SolverClass(config);
      this._items.set(key, solver);
      if (this._items.size > this._maxSize) {
        const oldestKey = this._items.keys().next().value;
        this._items.delete(oldestKey);
      }
      return solver;
    }

    clear() {
      this._items.clear();
    }

    get size() {
      return this._items.size;
    }
  }

  return {
    SearchTimeout,
    SolverConfig,
    ExprTree,
    TchislaSolver,
    AllSolutionsSolver,
    SolverCache,
    canonicalKey,
    exactIroot,
    exactIrootNum,
    exactIrootBig,
    normalizeDigits,
    parseDigits,
    formatDigitsLabel,
    parseRange,
    valAdd,
    valSubAbs,
    valMul,
    valDiv,
    valPowExact,
    limitDenominator,
  };
});
