"""Exact tests of the statements and of the steps of the proofs in paper/paper.pdf. Python standard library only.
Only whole numbers and fractions are used; roots are avoided by comparing squares. No proof depends on this program.
At the end each test is run again with a planted error, and has to notice it."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, lcm


def need(condition, *what):      # not "assert", which python -O switches off
    if not condition:
        raise AssertionError(what)


def subset_sums(x):
    """for j = 0, ..., N the list of the sums of all j-element subsets"""
    return [[sum(c) for c in combinations(x, j)] for j in range(len(x) + 1)]


def scaled(x):
    """whole numbers T, L with f(x) = T/L, from the subset formula"""
    N = len(x)
    L = lcm(*(comb(N, j) for j in range(N + 1)))
    return sum(L // comb(N, j) * sum(map(abs, s)) for j, s in enumerate(subset_sums(x))), L


def f(x):
    return Q(*scaled(x))


def vectors(N, R):
    """all whole-number vectors with entries from -R to R and sum 0, up to order, except 0"""
    return [x for x in combinations_with_replacement(range(-R, R + 1), N) if sum(x) == 0 and any(x)]


BOXES = ((2, 6), (3, 14), (4, 10), (5, 7), (6, 5), (7, 4), (8, 3), (9, 2))


# ---------------------------------------------------------------- the quantity of the source
def definition(e=0):
    """mean of sum |a_i - i/N| over the different sequences = mean over all orders = subset formula"""
    k = 0
    for N in range(1, 7):
        for g in combinations_with_replacement(range(1, 5 if N < 6 else 4), N):
            total = sum(g)
            rows = {}
            for p in permutations(g):
                rows[p] = rows.get(p, 0) + 1
            need(len(set(rows.values())) == 1)
            r = lambda p: sum(abs(Q(sum(p[:i]), total) - Q(i + e, N)) for i in range(1, N + 1))
            mean = sum(map(r, rows)) / len(rows)
            need(mean == f([Q(a, total) - Q(1, N) for a in g]), g)
            k += 1
    return f"the source's mean over the different sequences is f(x): {k} multisets of up to 6 gaps"


def by_hand(e=0):
    """the example of the README: a stick of length 12 in three pieces"""
    marks = {p: abs(p[0] - 4) + abs(p[0] + p[1] - 8) for p in permutations((7, 3, 2))}
    need(marks == {(7, 3, 2): 5, (7, 2, 3): 4, (3, 7, 2): 3, (2, 7, 3): 3, (3, 2, 7): 4, (2, 3, 7): 5 + e})
    need(f((3, -1, -2)) == 4 and f((-1, 0, 1)) == Q(4, 3) and f((2, -1, -1)) == Q(8, 3))
    return "the example with a stick of length 12"


# ---------------------------------------------------------------- the theorem
def theorem(e=0):
    """18 f^2 >= (N+1)^2 |x|^2 and 9N f^2 <= (N+1)^2 (N-1) |x|^2, with the cases of equality; 108 f^2 >= 5 (N+1)^2 |x|^2"""
    k = low = high = 0
    for N, R in BOXES:
        for x in vectors(N, R):
            T, L = scaled(x)
            right = (N + 1) ** 2 * L * L * sum(a * a for a in x)
            a, b = (18 - e) * T * T - right, right * (N - 1) - 9 * N * T * T
            need(a >= 0 and b >= 0, x)
            need((a == 0) == (sum(1 for v in x if v) == 2), x)
            need((b == 0) == (sum(1 for v in x if v != x[0]) == 1 or sum(1 for v in x if v != x[-1]) == 1), x)
            need(108 * T * T > 5 * right, x)
            need(T * 3 >= (N + 1) * L * max(map(abs, x)), x)
            k, low, high = k + 1, low + (a == 0), high + (b == 0)
    return f"the theorem: {k} vectors with 2 to 9 entries, equality {low} times on the left and {high} times on the right, only as stated"


def examples(e=0):
    """E|S_j| for the two extremal vectors"""
    for N in range(2, 11):
        y = N - 1
        for x, j_value in (((y, -y) + (0,) * (N - 2), 2 * y), ((y,) + (-1,) * y, 2 * y)):
            s = subset_sums(x)
            for j in range(N + 1):
                need(Q(sum(map(abs, s[j])), comb(N, j)) == Q(j_value * j * (N - j), N * (N - 1) + e))
            need(f(x) == Q((N + 1) * y, 3))
    return "the two extremal vectors, N = 2 to 10"


def constants(e=0):
    """squares of the best constants for fixed N; largest (4/9)^2 2/3 at N = 3 only, smallest above 1/18"""
    for N in range(2, 3001):
        high = Q((N - 1) * (N + 1) ** 2, 9 * N ** 3)
        need((high == Q(16, 81) * Q(2, 3)) == (N == 3 + e) and high <= Q(32, 243))
        low = Q((N + 1) ** 2, 18 * N ** 2)
        need(Q(1, 18) < low <= Q(1, 18) * (1 + Q(3, N)))
        # standard deviation with division by N-1
        need(low * Q(N - 1, N) > Q(1, 18) and high * Q(N - 1, N) < Q(1, 9))
    return "the constants, N = 2 to 3000"


# ---------------------------------------------------------------- the steps of the proofs
def shifts(e=0):
    """N f = sum of E|S_i - S_l| and E V = (N+1)|x|^2/12, over all orders"""
    k = 0
    for N, R in ((2, 4), (3, 5), (4, 4), (5, 3), (6, 2)):
        for x in vectors(N, R):
            differences = spread = count = 0
            for p in permutations(x):
                S = [sum(p[:i]) for i in range(N)]
                differences += sum(abs(a - b) for a in S for b in S)
                spread += N * sum(a * a for a in S) - sum(S) ** 2       # N V
                count += 1
            need(Q(differences, count) == N * f(x), x)
            need(Q(spread, count * N) == Q((N + 1 + e) * sum(a * a for a in x), 12), x)
            k += 1
    return f"cyclic shifts and the mean of V: {k} vectors, all orders"


def mean_difference(e=0):
    """(sum |y_i - y_l|)^2 <= 4 N(N^2-1)/3 V, with equality only for equally spaced numbers"""
    k = 0
    for N, R in ((2, 9), (3, 9), (4, 8), (5, 7), (6, 7)):
        for y in combinations_with_replacement(range(R + 1), N):
            left = sum(abs(a - b) for a in y for b in y)
            need(left == 2 * sum((2 * i - N + 1) * a for i, a in enumerate(y)))
            nv = N * sum(a * a for a in y) - sum(y) ** 2
            gap = 4 * (N * N - 1 - e) * nv - 3 * left ** 2
            need(gap >= 0, y)
            need((gap == 0) == (len({b - a for a, b in zip(y, y[1:])}) == 1), y)
            k += 1
    return f"the bound for the mean difference: {k} vectors, equality only for equal steps"


def intervals(e=0):
    """if in every order S_0, ..., S_(N-1) are N consecutive whole numbers, then all entries but one are equal"""
    k = found = 0
    for N in range(2, 8):
        for x in vectors(N, N - 1):
            good = True
            for p in permutations(x):
                S = [sum(p[:i]) for i in range(N)]
                if len(set(S)) < N or max(S) - min(S) != N - 1:
                    good = False
                    break
            need(good == (x in (tuple([-(N - 1)] + [1] * (N - 1)), tuple([-1] * (N - 1) + [N - 1 + e]))), x)
            k, found = k + 1, found + good
    return f"consecutive partial sums in every order: {found} of {k} vectors, N = 2 to 7, only the stated ones"


def signs(e=0):
    """2 (E|sum e_i c_i|)^2 >= |c|^2, and E(sum e_i c_i)^4 = 3|c|^4 - 2 sum c_i^4"""
    k = 0
    for n, R in ((1, 9), (2, 9), (3, 9), (4, 7), (5, 5), (6, 4), (7, 3)):
        for c in combinations_with_replacement(range(R + 1), n):
            values = [sum(s * a for s, a in zip(eps, c)) for eps in product((1, -1), repeat=n)]
            q = sum(a * a for a in c)
            need((2 - e) * sum(map(abs, values)) ** 2 >= 4 ** n * q, c)
            need(sum(v ** 4 for v in values) == 2 ** n * (3 * q * q - 2 * sum(a ** 4 for a in c)), c)
            k += 1
    return f"random signs: {k} vectors with 1 to 7 entries"


def moments(e=0):
    """the integrals over t and p; a j-element subset has the weight 1/((N+1) C(N,j))"""
    k = 0
    for N, R in ((2, 5), (3, 5), (4, 4), (5, 3), (6, 2), (7, 1)):
        for x in vectors(N, R):
            q, s4 = sum(a * a for a in x), sum(a ** 4 for a in x)
            S2 = S4 = R1 = R2 = Q(0)
            for j in range(N + 1):
                weight = Q(1, (N + 1) * comb(N, j))
                for c in combinations(x, j):
                    X, r = sum(c), sum(c) ** 2 + sum(a * a for a in c)
                    S2, S4, R1, R2 = S2 + weight * X ** 2, S4 + weight * X ** 4, R1 + weight * r, R2 + weight * r * r
            need(S2 == Q(q, 6) and S4 == Q(q * q, 10) - Q(s4, 30), x)
            need(R1 == Q(2 * q, 3) and R2 == Q(3 * q * q, 5) + Q((2 + e) * s4, 15), x)
            k += 1
    return f"the moments in the proofs of the lower bounds: {k} vectors"


def halving(e=0):
    """twice the mean of |S| over t <= 1/2 = mean over p of the mean over B of E|X_B + sum of signs|/2"""
    k = 0
    for N, R in ((2, 3), (3, 4), (4, 3), (5, 2), (6, 1)):
        for x in vectors(N, R):
            total = Q(0)
            for j in range(N + 1):
                for c in combinations(x, j):
                    inner = Q(sum(abs(eps[0] * sum(c) + sum(s * a for s, a in zip(eps[1:], c))) for eps in product((1, -1), repeat=j + 1)), 2 ** (j + 1))
                    total += inner / (2 + e) / ((N + 1) * comb(N, j))
            need(total == f(x) / (N + 1), x)
            k += 1
    return f"the step to random signs: {k} vectors"


def polynomial(e=0):
    """s - (3s^2 - s^4)/2 = s(s-1)^2(s+2)/2, degree 4, so 5 points suffice"""
    for s in range(-3, 4):
        need(2 * s - (3 * s ** 2 - s ** 4) == s * (s - 1) ** 2 * (s + 2 + e))
    return "the polynomial below the root"


TESTS = (definition, by_hand, theorem, examples, constants, shifts, mean_difference, intervals, signs, moments, halving, polynomial)
for test in TESTS:
    print("ok  ", test())
caught = 0
for test in TESTS:
    try:
        test(1)
    except AssertionError:
        caught += 1
    else:
        print("NOT NOTICED: planted error in", test.__name__)
print(f"planted errors found: {caught} of {len(TESTS)}")
if caught != len(TESTS):
    raise SystemExit("A TEST FAILED")
print("ALL TESTS PASS")
