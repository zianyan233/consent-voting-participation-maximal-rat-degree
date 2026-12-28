"""Finite checks for consent voting. Run with assertions enabled."""
from itertools import permutations, product, combinations_with_replacement

assert __debug__


def check(m, last, majority=False):
    # Alternative zero is the default; orders list the best first.
    C = tuple(range(m))
    orders = list(permutations(C))
    R = range(len(orders))
    pos = [tuple(p.index(x) for x in C) for p in orders]
    weak = [set(p[:p.index(0)+1]) for p in orders]

    def choose(P):
        menu = set(C).intersection(*(weak[r] for r in P))
        if not majority:
            return next(x for x in orders[P[0]] if x in menu)
        assert m == 3
        if len(menu) == 3:
            return 1 if 2*sum(pos[r][1] < pos[r][2] for r in P) >= len(P) else 2
        return max(menu)  # at most one non-default candidate

    # Every ordered profile: test participation for every deletion,
    # Pareto efficiency and failure of dictatorship for each identity.
    print(('majority' if majority else 'chair'), 'm =', m)
    prev = {(): 0}
    for n in range(1, last+1):
        out = {}
        not_dictator = set()
        for P in product(R, repeat=n):
            x = out[P] = choose(P)
            assert all(x in weak[r] for r in P)
            assert all(any(pos[r][x] <= pos[r][z] for r in P) for z in C)
            for i, r in enumerate(P):
                old = prev[P[:i] + P[i+1:]]
                assert pos[r][x] <= pos[r][old]
                if orders[r][0] != x:
                    not_dictator.add(i)
        assert set(out.values()) == set(C)
        prev = out
        if n == 1:
            continue
        assert len(not_dictator) == n

        # One unknown is sufficient: a gain at any less informed
        # information set can be fixed down to that case. Exploit
        # permutation symmetry among nonchairs, or all voters for majority.
        def lines():
            for F in combinations_with_replacement(R, n-2):
                yield 'first', lambda t, u: (t, u) + F
                if not majority:
                    yield 'second', lambda t, u: (u, t) + F
            if not majority and n >= 3:
                for h in R:
                    for F in combinations_with_replacement(R, n-3):
                        yield 'third', lambda t, u: (h, t, u) + F

        cases = profitable = 0
        for role, profile in lines():
            # Consume the closure before advancing the generator.
            rows = [tuple(out[profile(t, u)] for u in R) for t in R]
            for t in R:
                for lie in R:
                    if lie == t:
                        continue
                    cases += 1
                    a, b = rows[t], rows[lie]
                    if a == b:
                        continue
                    for x, y in zip(a, b):
                        if pos[t][y] < pos[t][x]:
                            assert majority or role != 'first'
                            assert x != 0 and x not in weak[lie]
                            # Test the actual completion used in the proof.
                            u = orders.index((x, 0) + tuple(z for z in C if z not in (x, 0)))
                            assert (a[u], b[u]) == (x, 0)
                            assert pos[t][x] < pos[t][0]
                            profitable += 1
        assert profitable > 0
        print('n =', n, 'profiles =', len(out), 'one-hidden tests =', cases,
              'gain instances reversed =', profitable, 'degree =', n-1)


if __name__ == '__main__':
    check(3, 6)
    check(4, 4)
    check(3, 6, True)
    print('All finite checks passed.')
