#!/usr/bin/env python3
"""Standalone checks for the manuscript. Run: python3 -B verify.py

The finite constants and mask checks use integer/rational arithmetic. The
small-law entropy regressions use floats. No large codebook is materialized.
"""
if not __debug__:
    raise SystemExit("Run with assertions enabled (no -O or PYTHONOPTIMIZE).")

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import fsum, log2, prod, sqrt
from random import Random


def remainder(a, b):
    """Polynomial remainder over the binary field, coefficients low bit first."""
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def multiply(a, b, modulus=0x11D):
    value = 0
    for s in range(b.bit_length()):
        if (b >> s) & 1:
            value ^= a << s
    return remainder(value, modulus)


def check_masks():
    remainders = [[remainder(0x11D, candidate)
                   for candidate in range((1 << deg) + 1, 1 << (deg+1), 2)]
                  for deg in range(1, 5)]
    assert remainders == [[1], [2, 2], [2, 2, 5, 2], [13, 11, 12, 8, 10, 2, 2, 10]]
    assert all(all(row) for row in remainders)
    masks = [(j << 8) | (multiply(j, multiply(j, j)) ^ 1) for j in range(256)]
    assert min(masks) > 0 and max(masks) < 65536 and len(set(masks)) == 256
    # For every column the low nonzero bit pairs all seeds with opposite signs.
    for h in masks:
        bit = h & -h
        assert bit & (bit-1) == 0 and bit & h == bit and bit != 0
    # This is the exhaustive condition on cross terms in the fourth moment.
    pair_sums = [a ^ b for a, b in combinations(masks, 2)]
    assert 0 not in pair_sums and len(set(pair_sums)) == len(pair_sums) == 32640

    # Independently evaluate a signed, non-uniform sum on all 65536 seeds.
    w = [((j*j + 13*j + 5) % 53) - 26 for j in range(256)]
    z = [0]*65536
    for h, a in zip(masks, w):
        z[h] = a
    width = 1
    while width < len(z):
        for start in range(0, len(z), 2*width):
            for a in range(start, start+width):
                b = a + width
                z[a], z[b] = z[a]+z[b], z[a]-z[b]
        width *= 2
    a2, a4 = sum(x*x for x in w), sum(x**4 for x in w)
    assert sum(z) == 0 and sum(x*x for x in z) == len(z)*a2
    assert sum(x**4 for x in z) == len(z)*(3*a2*a2-2*a4)
    print("PASS  256 balanced masks, 32640 distinct pair sums, exact fourth moment")


def check_bounds():
    B, k, q = 2**16, 256, 2
    S, d = B*k, B+k
    m = B*k*k*(B//q)
    assert S == 2**24 and m == S*S//q == 2**47
    assert 2*m == 2**48 and d == 65792
    assert F(3, k) < F(1, 3)**4
    factor = (1 + F(1, 3))/2
    assert factor == F(2, 3)
    assert F(m, S)/(factor**2*S) == F(9, 8)
    # Lower bound on log2(3/2), upper bound on twice the error allowance.
    assert F(3, 2)**12 > 2**7
    K = 32
    assert 4*F(d-1, 2**K) < F(1, 2**13)
    prior = 47 - F(24, 2)
    log_norm_upper = 12 - F(7, 12)
    priced = prior - log_norm_upper - F(1, 2**13)
    assert prior == 35 and priced == 23 + F(7, 12) - F(1, 2**13)
    n = 2**79
    largest_l = n//2
    # M_l = 2**(47*l) * (94*l+1), so only the multiplier needs to be stored.
    multiplier = 94*largest_l + 1
    extra = (multiplier-1).bit_length()
    assert extra == 85 and multiplier <= 2**extra
    rate = F(47*largest_l + extra, n)
    claimed_rate = F(47, 2) + F(1, 2**12)
    assert rate < claimed_rate
    assert F(m-1, n) < F(1, 2**16)**2 and F(1, n) < F(1, 2**39)**2
    noise_penalty = F(n, 2**100)
    distortion = F(1, 2**15)
    assert noise_penalty == F(1, 2**21)
    assert F(1, 2**16) + F(1, 2**39) + noise_penalty < distortion
    hb = priced - 2*K*distortion
    assert (claimed_rate, hb, hb-claimed_rate) == (
        F(96257, 4096), F(579533, 24576), F(1991, 24576))
    print("PASS  finite separation (rational bounds, incl. noisy version)")
    print("      HB rate lower bound =", hb, "  code rate upper bound =", claimed_rate)
    print("      gap lower bound =", hb-claimed_rate, "bits/sample")
    for q in (2, 8, 16, 256, 2**24):
        k = 3*q**4
        assert F(3, k) == F(1, q)**4
        # With log S canceled, lower bound on 2**(twice the additive gap).
        assert (1 / (q*(F(1, q)+F(1, q))))**2 * q == F(q, 4)
    print("PASS  q-ary extension constants")


def check_sharper_estimates():
    # Compare the positive radicals and logarithms by exact arithmetic.
    cutoff = 16*(2*F(163, 250)-1)
    assert cutoff > 1 and (cutoff**2 - 1)**2 > 512
    assert 250**47 > 2**29 * 163**47
    cost = 4*F(65792-1, 2**32) + F(1, 2**9) + F(85, 2**79)
    assert F(29, 47) - F(1, 2) - cost > F(23, 200) > F(1, 9)
    assert F(1, 2) < (1-F(1, 4))**2

    # For q=2, the field has order 16. Use the low bit as the projection.
    # The 13 input bits are the projected constant and three field coefficients.
    assert all(remainder(0x13, divisor) for divisor in (3, 5, 7))
    def mul16(a, b):
        result = 0
        for _ in range(4):
            if b & 1:
                result ^= a
            a = remainder(a << 1, 0x13)
            b >>= 1
        return result
    def column(j):
        powers = (j, mul16(j, j), mul16(j, mul16(j, j)))
        return 1 + sum((mul16(1 << r, x) & 1) << (1+4*i+r)
                       for i, x in enumerate(powers) for r in range(4))
    columns = [column(j) for j in range(16)]
    count = 0
    for quartet in combinations(columns, 4):
        span = {0}
        for c in quartet:
            span |= {a ^ c for a in span}
        assert len(span) == 16
        count += 1
    assert count == 1820
    assert 2 * (2 * 16**3)**2 * 16**2 // 2 == 2**17 * 2**17
    print("PASS  sharper constants and 1820 four-column ranks at q=2")


def check_two_letter():
    """Exact checks of Section 7.2, including a small model of the action."""
    from math import comb
    D, eta = F(1, 2**15), F(1, 2**18)
    failure = F(2*sum(comb(64, j) for j in range(16)), 2**64)
    assert failure + eta < D
    assert F(1, 4) - 20*D > 0
    for n in range(1, 21):
        for t in range(n//2+1):
            bad = sum(comb(n, j) for j in range(n+1) if min(j, n-j) < t)
            assert bad == 2*sum(comb(n, j) for j in range(t))
    for s in (1, 2, 8, 9, 16, 128):
        q = 2**s
        r = 4*q**3
        B, k = q*r**3, q*r
        d, S = B+k, B*k
        m = S*S//q
        assert d <= 2**7*q**10 and k == 4*q**4
        assert S == 2**8*q**14 and 2*m == 2**17*q**27
        # q/k + sqrt(2/k) <= 1/q^2, squaring the nonnegative difference.
        slack = F(1, q*q) - F(q, k)
        assert slack > 0 and slack**2 >= F(2, k)
        assert q*(r*B)**2 == m
        log_S, log_m = S.bit_length()-1, m.bit_length()-1
        assert 2**log_S == S and 2**log_m == m
        rate = F(64 + 16*log_m + 32*log_S, 64)
        assert rate == F(2 + F(log_m, 2) + log_S, 2) == 1 + log_S - F(s, 4)
        assert log_S - 1 - 2*D*(7+10*s+17) - rate == (F(1, 4)-20*D)*s - 2 - 48*D

    # The actual q=2 coefficient space has r=32. Check argument translation
    # on a binary basis, including the projection of the changed constant.
    modulus = 0x25  # x^5 + x^2 + 1
    assert all(remainder(modulus, divisor) for divisor in (3, 5, 7))

    field = range(32)
    products = [[multiply(a, b, modulus) for b in field] for a in field]

    def evaluate(u, x):
        a, b, c, d = u
        return a ^ (products[x][b ^ products[x][c ^ products[x][d]]] & 1)

    def shift(u, t):
        _, b, c, d = u
        return (evaluate(u, t), b ^ products[products[t][t]][d],
                c ^ products[t][d], d)

    basis = [(1, 0, 0, 0)] + [tuple((1 << bit) if pos == j else 0
                                      for pos in range(4))
                              for j in range(1, 4) for bit in range(5)]
    for t, u in product(field, basis):
        v = shift(u, t)
        assert shift(v, t) == u
        assert all(evaluate(v, x ^ t) == evaluate(u, x) for x in field)
    columns = [sum(evaluate(u, x) << i for i, u in enumerate(basis)) for x in field]
    for quartet in combinations(columns, 4):
        span = {0}
        for c in quartet:
            span |= {a ^ c for a in span}
        assert len(span) == 16

    # A smaller translation-closed family: all binary functions on two points.
    # Test transitivity, uniqueness and both decoders without computing the
    # parameter tuple from a target record. No norm bound is assumed here.
    def label(u, j):
        a, b = divmod(j, 2)
        return ((u >> a) & 1) ^ b

    def shifted(u, delta):
        return ((u & 1) << 1 | (u >> 1)) if delta else u

    def maps(delta, w, c):
        row = tuple(shifted(u, delta) ^ w for u in range(4))
        col = tuple(2*(a ^ delta) + (b ^ c ^ ((w >> (a ^ delta)) & 1))
                    for a, b in product(range(2), repeat=2))
        assert len(set(row)) == len(set(col)) == 4
        return row, col

    E = set(record_set(4, 4, label))
    actions = [(maps(t, w, c), maps(v, x, c))
               for c, t, v, w, x in product(range(2), range(2), range(2),
                                             range(4), range(4))]
    assert len(actions) == len(E) == 128
    for z in E:
        u, j, i, v = z
        targets = set()
        for (U, J), (V, I) in actions:
            zz = U[u], J[j], I[i], V[v]
            targets.add(zz)
            a, b = coordinates(0, z), coordinates(1, zz)
            assert (I.index(b[0]), U[a[0]]) == (a[2], b[2])
            assert (V.index(b[1]), J[a[1]]) == (a[3], b[3])
        assert targets == E
    print("PASS  two-letter parameters, binomial tail, field shifts and toy pair maps")


def record_set(B, k, lookup):
    return tuple((u, j, i, v) for u, j, i, v in
                 product(range(B), range(k), range(k), range(B))
                 if lookup(u, j) == lookup(v, i))


def coordinates(t, z):
    """In order Q1,Q2,A1,A2. Distinct indices/seed alphabets are implicit."""
    u, j, i, v = z
    return (u, j, i, v) if t == 0 else (i, v, u, j)


def entropy(weights):
    values = [float(x) for x in weights if x]
    total = fsum(values)
    return fsum((x/total)*log2(total/x) for x in values)


def marginals(p, ids):
    out = defaultdict(float)
    for z, mass in p.items():
        out[tuple(z[i] for i in ids)] += mass
    return out


def table_family(E, B, k, tag):
    dims = (B, k, k, B) if tag == 0 else (k, B, B, k)
    rows, cols, na, nb = dims
    support = {coordinates(tag, z) for z in E}
    matrices = []
    for f, g in product(product(range(na), repeat=rows),
                        product(range(nb), repeat=cols)):
        M = tuple(tuple(int((a, b, f[a], g[b]) in support)
                        for b in range(cols)) for a in range(rows))
        matrices.append((f, g, M))
    return dims, matrices


def transpose(M):
    return tuple(zip(*M))


def norm_small(M):
    if len(M) != 2:
        M = transpose(M)
    a, b = M
    x, y = sum(a), sum(b)  # 0-1 rows
    z = sum(i*j for i, j in zip(a, b))
    return sqrt((x+y+sqrt((x-y)**2+4*z*z))/2)


def check_posterior(p, tables, rho):
    """Independently compare entropy, Jensen mass and average over all tables."""
    (rows, cols, na, nb), family = tables
    m1, m2 = marginals(p, [0]), marginals(p, [1])
    j1, j2 = marginals(p, [0, 2]), marginals(p, [1, 3])
    def cond(joint, marginal, x, a, n):
        return joint[x, a]/marginal[x,] if marginal[x,] else 1/n
    h = (entropy(p.values()) + 0.5*(entropy(m1.values()) + entropy(m2.values()))
         - entropy(j1.values()) - entropy(j2.values()))
    parts, masses = [], []
    for (u, j, a, b), prob in p.items():
        mass = (sqrt(m1[u,]*m2[j,]) * cond(j1, m1, u, a, na)
                * cond(j2, m2, j, b, nb))
        masses.append(mass)
        if prob:
            parts.append(prob*log2(mass/prob))
    assert abs(h-fsum(parts)) < 1e-11 and h <= log2(fsum(masses)) + 1e-11
    total = 0
    for f, g, M in family:
        prob = (prod(cond(j1, m1, u, f[u], na) for u in range(rows))
                * prod(cond(j2, m2, j, g[j], nb) for j in range(cols)))
        total += prob*fsum(sqrt(m1[u,]*m2[j,])*M[u][j]
                           for u, j in product(range(rows), range(cols)))
    assert abs(total-fsum(masses)) < 1e-11 and total <= rho+1e-11
    return h


def check_auxiliaries():
    # Small asymmetric lookup with a full enumeration of both table families.
    B, k = 4, 2
    E = record_set(B, k, lambda u, j: (u >> j) & 1)
    assert len(E) == 32
    tables = [table_family(E, B, k, t) for t in range(2)]
    assert Counter(M for _, _, M in tables[0][1]) == Counter(
        transpose(M) for _, _, M in tables[1][1])
    rho = max(norm_small(M) for _, _, M in tables[0][1])
    rng = Random(5701)
    for t in range(2):
        for z in E:
            p = {coordinates(t, zz): float(z == zz) for zz in E}
            check_posterior(p, tables[t], rho)
    for _ in range(12):
        # Uniform X, arbitrary common and coupled private kernels given X.
        law = {}
        for t, z in product(range(2), E):
            kernel = {keys: rng.randrange(10) for keys in product(range(3), range(2), range(2))}
            norm = sum(kernel.values())
            q, s, a, b = coordinates(t, z)
            for (w, r, j), weight in kernel.items():
                law[t, z, w, r, j, q, s, a, b] = weight/(2*len(E)*norm)
        def H(*indices):
            return entropy(marginals(law, indices).values())
        posterior = 0.0
        for t, w in product(range(2), range(3)):
            pw = {coordinates(t, z): fsum(law[(t, z, w, r, j) + coordinates(t, z)]
                                          for r, j in product(range(2), repeat=2))
                  for z in E}
            mass = fsum(pw.values())
            posterior += mass * check_posterior(
                {x: p/mass for x, p in pw.items()}, tables[t], rho)
        common = private = hd = errors = 0.0
        K = 3
        c = log2(1 + (B+k-1)*2.0**-K)
        for r, q, a in [(3, 5, 7), (4, 6, 8)]:
            C = H(0, 1)-H(0, q)-H(0, 1, 2)+H(0, q, 2)
            P = H(0, 2, q, r)-H(0, 2, q)-H(0, 1, 2, r)+H(0, 1, 2)
            demand = H(0, 2, q, a)-H(0, 2, q)
            best = defaultdict(float)
            for key, p in marginals(law, [0, 2, q, r, a]).items():
                best[key[:-1]] = max(best[key[:-1]], p)
            e = 1-fsum(best.values())
            assert P+K*e+c >= demand-1e-11
            common += C/2
            private += P
            errors += e
            hd += demand
        prior = log2(len(E))-log2(B*k)/2
        assert abs(common+hd-(prior-posterior)) < 1e-11
        assert common+private+K*errors >= prior-log2(rho)-2*c-1e-11
    print("PASS  both transposed families, 136 posteriors, 12 coupled auxiliary laws")


def check_code():
    # Exercise the covering argument with a list smaller than all permutations.
    length = 5
    words = list(product(range(2), repeat=length))
    missing = {(a, b) for a in words for b in words if sum(a) == sum(b)}
    chosen = []
    for pi in permutations(range(length)):
        hits = {(a, tuple(a[i] for i in pi)) for a in words} & missing
        if hits:
            missing -= hits
            chosen.append(pi)
    assert not missing and len(chosen) < 120
    # Exhaust the end-to-end copy decoder with both tags and nontrivial records.
    E = record_set(2, 2, lambda u, j: u ^ j)
    assert len(E) == 8
    lists = [list(permutations(range(l))) for l in range(3)]
    checked = 0
    for tags in product(range(2), repeat=4):
        pos = [[s for s, t in enumerate(tags) if t == b] for b in range(2)]
        l = min(map(len, pos))
        def decode(side, index):
            out = [0]*4
            for s, j in enumerate(lists[l][index]):
                a, b = pos[0][s], pos[1][j]
                out[a], out[b] = side[b], side[a]
            return out
        for zs in product(E, repeat=4):
            z0, z1 = [[zs[s] for s in places[:l]] for places in pos]
            a, b = Counter(z0), Counter(z1)
            excess = list((a-b).elements())
            r = len(excess)
            assert 2*r == sum(abs(a[e]-b[e]) for e in E)
            edited = z1[:]
            for e, count in (b-a).items():
                for _ in range(count):
                    edited[edited.index(e)] = excess.pop()
            index = next(c for c, pi in enumerate(lists[l])
                         if all(z0[s] == edited[j] for s, j in enumerate(pi)))
            qs = [coordinates(t, z) for t, z in zip(tags, zs)]
            for h in range(2):
                out = decode([q[h] for q in qs], index)
                assert sum(o != q[h+2] for o, q in zip(out, qs)) <= 2*r+4-2*l
            checked += 1
    assert checked == 65536
    print("PASS  permutation cover and all 65536 toy blocks, both decoders")


if __name__ == "__main__":
    check_masks()
    check_bounds()
    check_sharper_estimates()
    check_two_letter()
    check_auxiliaries()
    check_code()
    print("All checks passed.")
