#!/usr/bin/env python3
"""Hermetic exact-integer verifier for the floor-sqrt(3) halving map (Draft 4).

All map evaluations, censuses, local sweeps, and cycle-exclusion bounds use
pure integer arithmetic via math.isqrt with zero floating-point decisions.
Archived empirical outputs in data/ (drift.out, excursions.out) are parsed
read-only so every reported empirical number is emitted to numbers.json.
"""

from __future__ import annotations

import math
from math import isqrt
from pathlib import Path
import re

from ouropen_emit import Emitter

# Anchor archived inputs on this script so replays work from any cwd
# (the draft folder or the root of an unpacked checker.zip).
DATA = Path(__file__).resolve().parent / "data"


def format_tex_int_grouped(n: int) -> str:
    """Group digits in threes for integers of four or more digits."""
    sign = "-" if n < 0 else ""
    return sign + f"{abs(n):,}".replace(",", "{,}")


class GroupedEmitter(Emitter):
    def emit_int(self, key: str, value: int, *, note: str = "", auxiliary: bool = False) -> int:
        return self.emit(
            key,
            int(value),
            tex=format_tex_int_grouped(int(value)),
            note=note,
            auxiliary=auxiliary,
        )


def T(n: int) -> int:
    return n // 2 if n % 2 == 0 else isqrt(3 * n * n)


def F(n: int) -> int:
    return n // 2 if n % 2 == 0 else isqrt(2 * n * n)


def T_ceil3(n: int) -> int:
    return n // 2 if n % 2 == 0 else isqrt(3 * n * n) + 1


def T_round3(n: int) -> int:
    return n // 2 if n % 2 == 0 else (isqrt(12 * n * n) + 1) // 2


def orbit(n: int, step=T, stop: int = 1, cap: int = 10**6) -> list[int]:
    xs = [n]
    while xs[-1] != stop and len(xs) <= cap:
        xs.append(step(xs[-1]))
    if xs[-1] != stop:
        raise AssertionError(f"orbit({n}) did not reach {stop} within {cap} steps")
    return xs


def descent(n: int, step=T, cap: int = 10**6) -> tuple[int, int]:
    x = n
    peak = n
    steps = 0
    while x >= n:
        x = step(x)
        steps += 1
        if x == n:
            raise AssertionError(f"cycle encountered at {n}")
        if steps > cap:
            raise AssertionError(f"step cap {cap} exceeded at {n}")
        if x > peak:
            peak = x
    return steps, peak


def base3_digits_frac_a_sqrt3(a: int, count: int) -> list[int]:
    m = count + 8
    scale = 3**m
    total = isqrt(3 * a * a * scale * scale)
    frac_int = total % scale
    guard = 3**8
    assert frac_int // guard == (frac_int + 1) // guard
    top = frac_int // guard
    digits = [0] * count
    for i in range(count - 1, -1, -1):
        digits[i] = top % 3
        top //= 3
    return digits


def certified_artanh_inv_m(m: int, scale: int, terms: int) -> tuple[int, int]:
    lo = 0
    hi = 0
    m2 = m * m
    p = m
    for k in range(terms):
        denom = (2 * k + 1) * p
        q = scale // denom
        lo += q
        hi += q + 1
        p *= m2
    tail_denom = (2 * terms + 1) * p * (m2 - 1)
    tail_num = scale * m2
    hi += tail_num // tail_denom + 1
    return lo, hi


def certified_logs(digits: int = 50) -> tuple[int, int, int, int, int, int, int]:
    scale = 10**digits
    a3_lo, a3_hi = certified_artanh_inv_m(3, scale, terms=80)
    ln2_lo, ln2_hi = 2 * a3_lo, 2 * a3_hi
    a5_lo, a5_hi = certified_artanh_inv_m(5, scale, terms=60)
    ln3_lo, ln3_hi = ln2_lo + 2 * a5_lo, ln2_hi + 2 * a5_hi
    s3_lo = isqrt(3 * scale * scale)
    s3_hi = s3_lo + 1
    assert s3_lo * s3_lo < 3 * scale * scale < s3_hi * s3_hi
    return scale, ln2_lo, ln2_hi, ln3_lo, ln3_hi, s3_lo, s3_hi


def find_cycles(step, limit: int, cap: int = 10**5) -> list[tuple[int, int]]:
    out = set()
    for n in range(1, limit + 1):
        seen = {}
        x = n
        while x not in seen and len(seen) < cap:
            seen[x] = len(seen)
            x = step(x)
        assert x in seen
        loop = [x]
        y = step(x)
        while y != x:
            loop.append(y)
            y = step(y)
        out.add((min(loop), len(loop)))
    return sorted(out)


def run() -> None:
    e = GroupedEmitter()

    # 1. Worked orbits and n <= 40
    o7 = orbit(7)
    o9 = orbit(9)
    o11 = orbit(11)
    o17 = orbit(17)
    o27 = orbit(27)
    o31 = orbit(31)
    e.check("worked_7", o7 == [7, 12, 6, 3, 5, 8, 4, 2, 1])
    e.check("worked_9", o9 == [9, 15, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1])
    e.check("worked_11", o11 == [11, 19, 32, 16, 8, 4, 2, 1])
    e.check("worked_17", o17 == [17, 29, 50, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1])
    e.check("worked_27", len(o27) - 1 == 19 and max(o27) == 116)
    e.check("worked_31", len(o31) - 1 == 89 and max(o31) == 3836 and o31.index(3836) == 36)

    odd31 = sum(1 for x in o31[:-1] if x % 2 == 1)
    even31 = (len(o31) - 1) - odd31
    first_below_31_idx = next(i for i, v in enumerate(o31) if v < 31)
    first_below_31_val = o31[first_below_31_idx]
    e.check("worked_31_details", odd31 == 47 and even31 == 42 and first_below_31_idx == 70 and first_below_31_val == 27)

    e.emit_int("steps_7", len(o7) - 1)
    e.emit_int("peak_7", max(o7))
    e.emit_int("steps_9", len(o9) - 1)
    e.emit_int("peak_9", max(o9))
    e.emit_int("steps_11", len(o11) - 1)
    e.emit_int("peak_11", max(o11))
    e.emit_int("steps_31", len(o31) - 1)
    e.emit_int("odd_31", odd31)
    e.emit_int("even_31", even31)
    e.emit_int("peak_31", max(o31))
    e.emit_int("peak_step_31", o31.index(max(o31)))
    e.emit_int("drop_step_31", first_below_31_idx)
    e.emit_int("drop_val_31", first_below_31_val)

    counts40 = [len(orbit(n)) - 1 for n in range(1, 41)]
    other_max40 = max(c for idx, c in enumerate(counts40, 1) if idx != 31)
    e.check("small_starts_40", other_max40 == 21 and [counts40[k - 1] for k in (29, 30, 31, 32, 33)] == [12, 12, 89, 5, 21])
    e.emit_int("max_other_40", other_max40)

    # 2. Theorem 1 double-odd census up to 10^6
    c_m1 = 0
    c_m2 = 0
    for n in range(1, 10**6 + 1, 2):
        y = T(n)
        if y % 2 == 0:
            continue
        z = T(y)
        if z == 3 * n - 1:
            c_m1 += 1
        elif z == 3 * n - 2:
            c_m2 += 1
        else:
            raise AssertionError(f"double-odd mismatch at {n}")
    tot_dbl = c_m1 + c_m2
    e.check("double_odd_census", tot_dbl == 250005 and c_m1 == 144339 and c_m2 == 105666)
    e.emit_int("dbl_total", tot_dbl)
    e.emit_int("dbl_m1", c_m1)
    e.emit_int("dbl_m2", c_m2)
    e.emit("dbl_m1_pct", round(100.0 * c_m1 / tot_dbl, 1), tex=f"{100.0 * c_m1 / tot_dbl:.1f}")
    e.emit("dbl_m2_pct", round(100.0 * c_m2 / tot_dbl, 1), tex=f"{100.0 * c_m2 / tot_dbl:.1f}")

    # 3. Theorem 2 odd-run check on odd n in [3, 200,001]
    runs_k1 = 0
    max_len = 0
    max_len_start = 0
    max_k = 0
    first_max_k = 0
    for n0 in range(3, 200002, 2):
        seq = [n0]
        x = n0
        while True:
            nxt = T(x)
            if nxt % 2 == 0:
                break
            seq.append(nxt)
            x = nxt
        L = len(seq)
        k = (L - 1) // 2
        if L > max_len:
            max_len = L
            max_len_start = n0
        if k > max_k:
            max_k = k
            first_max_k = n0
        if k >= 1:
            runs_k1 += 1
            a = n0 - 1
            p3 = 1
            for j in range(k + 1):
                assert seq[2 * j] == p3 * a + 1
                p3 *= 3
            if k >= 2:
                digs = base3_digits_frac_a_sqrt3(a, k)
                assert all(d in (0, 2) for d in digs)
                pref = digs[: k - 1]
                assert all(d == 0 for d in pref) or all(d == 2 for d in pref)
            assert 3 ** (k - 1) < 4 * a
    e.check("odd_runs_200001", runs_k1 == 21133 and first_max_k == 59363 and max_k == 9 and max_len == 20 and max_len_start == 81091)
    d59 = "".join(map(str, base3_digits_frac_a_sqrt3(59362, 14)))
    d81 = "".join(map(str, base3_digits_frac_a_sqrt3(81090, 14)))
    e.check("odd_runs_ternary_prefixes", d59 == "00000000020220" and d81 == "22222222220110")
    e.emit_int("odd_runs_count", runs_k1)
    e.emit_int("odd_run_first_k9", first_max_k)
    e.emit_int("odd_run_longest_len", max_len)
    e.emit_int("odd_run_longest_start", max_len_start)

    # 4. Theorem 3 block census over odd v <= 4 x 10^6
    e.check("block_ratio_alg", 3 < 64 and 4 * 64 == 256 and 3 * 121 == 363 and 256 < 363)
    chain = [1793]
    v = 1793
    while v % 2 == 1 and T(v) % 2 == 1 and T(T(v)) == 3 * v - 1:
        v = (3 * v - 1) // 2
        chain.append(v)
    e.check("block_chain_1793", chain == [1793, 2689, 4033, 6049, 9073])

    bcounts = [0, 0, 0, 0, 0, 0]
    bfirst: dict[int, int] = {}
    for v0 in range(1, 4_000_001, 2):
        k = 0
        v = v0
        while True:
            y = isqrt(3 * v * v)
            if (y & 1) == 0:
                break
            z = isqrt(3 * y * y)
            if z != 3 * v - 1:
                break
            k += 1
            v = (3 * v - 1) >> 1
            if (v & 1) == 0:
                break
        assert k <= 4
        bcounts[k] += 1
        if k not in bfirst:
            bfirst[k] = v0
    e.check("block_census_4m", bcounts == [1422649, 494016, 72669, 9693, 973, 0] and bfirst == {0: 1, 1: 3, 2: 17, 3: 241, 4: 1793})
    for idx, val in enumerate(bcounts):
        e.emit_int(f"blocks_c{idx}", val)

    # 5. Theorem 4 companion floor-sqrt(2) check on odd x in [3, 10^5]
    p2_11 = orbit(11, step=F)
    e.check("sqrt2_orbit_11", p2_11 == [11, 15, 21, 29, 41, 57, 80, 40, 20, 10, 5, 7, 9, 12, 6, 3, 4, 2, 1])
    e0 = e1 = e2 = 0
    max_j = 0
    for x in range(3, 100_001, 2):
        y0 = F(x)
        if y0 % 2 == 0:
            assert y0 // 2 < x
            e0 += 1
            continue
        j = 0
        xj = x
        yj = y0
        while True:
            assert xj == (1 << j) * (x - 1) + 1
            assert yj == (1 << j) * (y0 - 1) + 1
            z = F(yj)
            if z == 2 * xj - 2:
                assert z == (1 << (j + 1)) * (x - 1)
                assert z % (1 << (j + 2)) == 0
                assert z // (1 << (j + 2)) == (x - 1) // 2 < x
                e2 += 1
                break
            assert z == 2 * xj - 1
            j += 1
            xj = z
            yj_next = F(xj)
            if yj_next % 2 == 0:
                assert yj_next == (1 << j) * (y0 - 1)
                assert yj_next % (1 << (j + 1)) == 0
                assert yj_next // (1 << (j + 1)) == (y0 - 1) // 2 < x
                e1 += 1
                break
            yj = yj_next
        if j > max_j:
            max_j = j
    e.check("sqrt2_census_100k", e0 + e1 + e2 == 49999 and e0 == 24998 and e1 == 10357 and e2 == 14644 and max_j == 14)
    e.emit_int("sqrt2_starts", e0 + e1 + e2)
    e.emit_int("sqrt2_e0", e0)
    e.emit_int("sqrt2_e1", e1)
    e.emit_int("sqrt2_e2", e2)
    e.emit_int("sqrt2_max_j", max_j)

    # 6. Local descent sweep n <= 10^5 and sibling cycles n <= 200
    longest = (0, 0)
    highest = (0, 0)
    total_steps = 0
    for n in range(3, 100_001, 2):
        st, pk = descent(n)
        total_steps += st
        longest = max(longest, (st, -n))
        highest = max(highest, (pk, -n))
    e.check("local_sweep_100k", total_steps == 523820 and longest == (535, -67469) and highest == (32662063434046250, -67469))
    e.emit_int("sweep100k_steps", total_steps)
    e.emit_int("sweep100k_longest", longest[0])
    e.emit_int("sweep100k_start", -longest[1])
    e.emit_int("sweep100k_peak", highest[0])
    e.emit("sweep100k_peak_sci", f"{highest[0] / 1e16:.2f}", tex=f"{highest[0] / 1e16:.2f}")

    c_floor = find_cycles(T, 200)
    c_ceil = find_cycles(T_ceil3, 200)
    c_round = find_cycles(T_round3, 200)
    e.check("sibling_cycles_200", c_floor == [(1, 1)] and c_ceil == [(1, 2), (3, 2), (19, 18), (37, 9)] and c_round == [(1, 2), (49, 52)])

    # 7. Exact integer cycle-product checks (L < 1,192 and L >= 398,655)
    scale, ln2_lo, ln2_hi, ln3_lo, ln3_hi, s3_lo, s3_hi = certified_logs(digits=50)
    ln_s3_lo = ln3_lo // 2
    ln_s3_hi = (ln3_hi + 1) // 2

    worst_ub_1191 = 0
    worst_pair_1191 = (0, 0)
    critical_pairs_1191 = 0
    for a in range(1, 1192):
        b = (a * ln_s3_lo) // ln2_hi
        while (1 << (2 * (b + 1))) < (3**a):
            b += 1
        while b >= 1 and (1 << (2 * b)) >= (3**a):
            b -= 1
        b = min(b, 1191 - a)
        if b < 1:
            continue
        critical_pairs_1191 += 1
        delta_lo = a * ln_s3_lo - b * ln2_hi
        assert delta_lo > 0
        nmin_ub = ((a * scale + delta_lo) * scale) // (delta_lo * s3_lo) + 1
        if nmin_ub > worst_ub_1191:
            worst_ub_1191 = nmin_ub
            worst_pair_1191 = (a, b)
    e.check("cycle_excl_1192", worst_pair_1191 == (53, 42) and worst_ub_1191 == 29309 and critical_pairs_1191 == 1189)
    e.emit_int("crit_pairs_1191", critical_pairs_1191)
    e.emit_int("worst_nmin_1191", worst_ub_1191)

    ext_bound = 12 * 10**9
    denom_lo = s3_lo * ext_bound - scale
    first_unexcl = None
    unexcl_cnt = 0
    for b in range(1, 10**6 + 1):
        a_lo = (b * ln2_lo) // ln_s3_hi + 1
        while a_lo > 1 and (a_lo - 1) * ln_s3_lo > b * ln2_hi:
            a_lo -= 1
        while a_lo * ln_s3_hi <= b * ln2_lo:
            a_lo += 1
        a = a_lo
        delta_lo = a * ln_s3_lo - b * ln2_hi
        assert delta_lo > 0
        if delta_lo * denom_lo < a * scale * scale:
            unexcl_cnt += 1
            if first_unexcl is None:
                first_unexcl = (a, b, a + b)
    e.check("cycle_excl_ext", first_unexcl == (222404, 176251, 398655) and unexcl_cnt == 52)
    e.emit_int("unexcl_pairs_1m", unexcl_cnt)

    # 8. Negative-mutation controls and Section 1 Python box
    c_mut = find_cycles(T_ceil3, 50)
    e.check("mut_ceil", len(c_mut) > 1 and (3, 2) in c_mut and (19, 18) in c_mut)

    n_big = 10**16 + 1
    exact_big = isqrt(3 * n_big * n_big)
    float_big = int(n_big * math.sqrt(3.0))
    e.check("mut_float64", exact_big == 17320508075688774 and float_big == 17320508075688772 and exact_big - float_big == 2)
    e.emit_int("big_exact", exact_big)
    e.emit_int("big_float", float_big)

    # Section 1 Python box verbatim (from math import isqrt at module top)
    def step(n): return n // 2 if n % 2 == 0 else isqrt(3 * n * n)
    def path(n):
        xs = [n]
        while xs[-1] != 1: xs.append(step(xs[-1]))
        return xs
    assert len(path(9)) - 1 == 12 and max(path(9)) == 74
    assert len(path(31)) - 1 == 89 and max(path(31)) == 3836
    assert all(step(step(n)) in (3*n-1, 3*n-2)
               for n in range(1, 10000, 2) if step(n) % 2)
    e.check("box1_9", len(path(9)) - 1 == 12 and max(path(9)) == 74)
    e.check("box1_31", len(path(31)) - 1 == 89 and max(path(31)) == 3836)
    e.check("box1_dbl", all(step(step(n)) in (3 * n - 1, 3 * n - 2) for n in range(1, 10000, 2) if step(n) % 2))

    # Emit exact decimal coordinates for Figure 2 caption (L, U, d_3 at 1793)
    s3_f = math.sqrt(3.0)
    L_val = -2.0 * (s3_f - 1.0) / 3.0
    U_val = 1.0 - 2.0 / s3_f
    scale18 = 10**18
    frac_6049 = (isqrt(3 * 6049 * 6049 * scale18 * scale18) % scale18) / scale18
    d3_val = frac_6049 - (s3_f - 1.0)
    e.check("block_window_decimals", f"{L_val:.3f}" == "-0.488" and f"{U_val:.3f}" == "-0.155" and f"{d3_val:.3f}" == "-0.557")
    e.emit("block_L_dec", f"{L_val:.3f}", tex=f"{L_val:.3f}")
    e.emit("block_U_dec", f"{U_val:.3f}", tex=f"{U_val:.3f}")
    e.emit("block_d3_dec", f"{d3_val:.3f}", tex=f"{d3_val:.3f}")

    # 9. Parse archived empirical drift and excursion outputs from data/
    drift_text = (DATA / "drift.out").read_text(encoding="utf-8")
    m_s3 = re.search(r"floor\(n x sqrt3\), this map\s+drift (-0\.\d+) per step, odd share (0\.\d+);.* (-0\.\d+) exact phase chain", drift_text)
    m_col = re.search(r"\(3n \+ 1\)/2, Collatz\s+drift (-0\.\d+)", drift_text)
    m_s2 = re.search(r"floor\(n x sqrt2\)\s+drift (-0\.\d+)", drift_text)
    e.check("parse_drift_out", bool(m_s3 and m_col and m_s2))
    assert m_s3 and m_col and m_s2
    e.emit("drift_sqrt3", m_s3.group(1), tex=m_s3.group(1))
    e.emit("odd_share_sqrt3", m_s3.group(2), tex=m_s3.group(2))
    e.emit("drift_phase_chain", m_s3.group(3), tex=m_s3.group(3))
    e.emit("drift_collatz", m_col.group(1), tex=m_col.group(1))
    e.emit("drift_sqrt2", m_s2.group(1), tex=m_s2.group(1))

    exc_text = (DATA / "excursions.out").read_text(encoding="utf-8")
    ratios_mid = []
    for line in exc_text.splitlines():
        parts = line.split()
        if len(parts) == 5 and parts[0] in {"1e+03", "3.16e+03", "1e+04", "3.16e+04", "1e+05", "3.16e+05", "1e+06", "3.16e+06", "1e+07", "3.16e+07", "1e+08", "3.16e+08", "1e+09", "3.16e+09", "1e+10", "3.16e+10", "1e+11", "3.16e+11", "1e+12"}:
            ratios_mid.append(float(parts[3]))
    e.check("parse_excursions_out", len(ratios_mid) == 19 and all(0.85 <= r <= 1.15 for r in ratios_mid))
    max_dev_pct = int(math.ceil(max(abs(r - 1.0) for r in ratios_mid) * 100.0))
    e.check("excursion_dev_15", max_dev_pct == 15)
    e.emit_int("excursion_dev_pct", max_dev_pct)

    # 10. Summary check table rows
    rows = "\n".join([
        r"Worked orbits \& $n \le 40$ & $n \in [1, 40]$ & $7$ ($8$), $9$ ($12$, peak $74$), $11$ ($7$), $31$ ($89$, peak $3{,}836$); others $\le 21$ & Lean~4 \\",
        r"Local convergence sweep & all $n \le 29{,}697$ & Every $n \in [1, 29{,}697]$ reaches $1$ (29 binary chunks) & Lean~4 \\",
        r"Sibling cycles ($\lfloor\cdot\rfloor, \lceil\cdot\rceil, \mathrm{round}$) & all $n \le 200$ & Floor: $\{1\}$; ceil: $4$ cycles; round: $2$ cycles (len $2, 52$) & Lean~4 \\",
        r"Unconditional cycle exclusion & all $a + b < 1{,}192$ & $n_{\min} \le 29{,}309$ (Farey $42/53, 485/612$); $\{1\}$ unique ($L < 1{,}192$) & Lean~4 \\",
        r"Conditional cycle bound & $n_{\min} \ge 5.07 \times 10^9$ & $L \ge 398{,}655$; $(222{,}404, 176{,}251)$ survives~\eqref{eq:cycle-ineq} at $n_{\min} = 1.2 \times 10^{10}$ & Lean~4 \\",
        r"\midrule",
        rf"Double-odd census (Thm.~\ref{{thm:double-odd}}) & odd $n \le 10^6$, $T(n)$ odd & ${format_tex_int_grouped(tot_dbl)}$ pairs: ${format_tex_int_grouped(c_m1)}$ ($3n-1$), ${format_tex_int_grouped(c_m2)}$ ($3n-2$), $0$ other & Local replay \\",
        rf"Odd-run census (Thm.~\ref{{thm:no-all-odd}}) & odd $n \in [3, 200{{,}}001]$ & ${format_tex_int_grouped(runs_k1)}$ runs ($k \ge 1$), $0$ violations; max ${max_len}$ odd at ${format_tex_int_grouped(max_len_start)}$ & Local replay \\",
        rf"$3v - 1$ block census (Thm.~\ref{{thm:block-bound}}) & odd $v \le 4 \times 10^6$ & ${format_tex_int_grouped(bcounts[0])}$ / ${format_tex_int_grouped(bcounts[1])}$ / ${format_tex_int_grouped(bcounts[2])}$ / ${format_tex_int_grouped(bcounts[3])}$ / ${bcounts[4]}$ / $0$ ($0..5$ blocks) & Local replay \\",
        rf"Extended local sweep & odd $n \in [3, 10^5]$ & First descent: ${format_tex_int_grouped(total_steps)}$ steps, max ${longest[0]}$, peak ${highest[0] / 1e16:.2f} \times 10^{{16}}$ (${format_tex_int_grouped(-longest[1])}$); all $n \le 10^5$ reach $1$ by induction & Local replay \\",
        r"\midrule",
        r"External C/GMP sweeps & all $n \le 2 \times 10^{10}$ & Every $n \le 1.3 \times 10^{10}$ \& blind $2 \times 10^{10}$ reach $1$; peak $2.4 \times 10^{31}$ & External C/GMP \\",
        r"Aimed \& random large starts & $18{,}184$ to $10^{300}$; $1{,}600$ to $160$d & All reach $1$; longest aimed $19{,}784$ steps; $0$ unresolved & External GMP \\",
    ])
    e.emit_table("checks_table_rows", rows)

    e.save()


if __name__ == "__main__":
    run()
