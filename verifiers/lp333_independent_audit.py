#!/usr/bin/env python3
"""Independent, standard-library-only audit for the LP(333) exclusion packet.

This program imports nothing from the two primary verifiers. It independently
rebuilds the relevant multiplier groups, multiplication orbits, 9-compressed
value sets, all eight compressed PAF sets, and the shift-111 certificate.
"""
from collections import Counter
from itertools import product
from math import gcd

L = 333
M = 9
R = 37
TARGET = -2 * R

GROUPS = {
    2: {1, 112, 223},
    7: {1, 73, 112, 184, 223, 295},
    9: {1, 73, 85, 211, 232, 286},
    10: {1, 73, 121, 175, 196, 322},
}


class AuditFailure(RuntimeError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AuditFailure(message)


def verify_group(group: set[int]) -> None:
    require(1 in group, "group lacks identity")
    require(all(gcd(x, L) == 1 for x in group), "group contains non-unit")
    require(all((a * b) % L in group for a in group for b in group),
            "group is not closed")


def multiplication_orbits(group: set[int]) -> list[tuple[int, ...]]:
    verify_group(group)
    unseen = set(range(L))
    result: list[tuple[int, ...]] = []
    while unseen:
        x = min(unseen)
        orbit = tuple(sorted({(g * x) % L for g in group}))
        require(set(orbit) <= unseen, "orbit overlap")
        unseen.difference_update(orbit)
        result.append(orbit)
    return result


def contribution_vector(orbit: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(sum(x % M == j for x in orbit) for j in range(M))


def paf(x: tuple[int, ...], shift: int) -> int:
    n = len(x)
    return sum(x[j] * x[(j + shift) % n] for j in range(n))


def local_values(classes: list[tuple[int, int]]) -> set[int]:
    values = {0}
    for contribution, count in classes:
        nxt = set()
        for old in values:
            for k in range(count + 1):
                nxt.add(old + (2 * k - count) * contribution)
        values = nxt
    return values


def audit_ids_9_10() -> None:
    reference_sets = None
    for idn in (9, 10):
        group = GROUPS[idn]
        orbits = multiplication_orbits(group)
        hist = Counter(map(len, orbits))
        vectors = Counter(contribution_vector(o) for o in orbits)

        require(len(orbits) == 59, f"ID {idn}: orbit count")
        require(hist == Counter({1: 3, 3: 2, 6: 54}), f"ID {idn}: histogram")
        require({g % 9 for g in group} == {1, 4, 7}, f"ID {idn}: mod-9 image")
        require(len({g % 37 for g in group}) == 6, f"ID {idn}: mod-37 image")

        parts = ((0,), (3,), (6,), (1, 4, 7), (2, 5, 8))
        values_by_part: list[set[int]] = []
        enumeration_space = 1
        for part in parts:
            rep = part[0]
            classes: list[tuple[int, int]] = []
            for vec, count in vectors.items():
                support = {j for j, value in enumerate(vec) if value}
                if support and support <= set(part):
                    require(all(vec[j] == vec[rep] for j in part),
                            f"ID {idn}: inconsistent contribution class")
                    classes.append((vec[rep], count))
                    enumeration_space *= count + 1
            values_by_part.append(local_values(classes))

        require(enumeration_space == 3_962_336, f"ID {idn}: enumeration space")
        pvals, qvals, rvals, uvals, vvals = values_by_part
        expected_fixed = {-37, -35, -25, -23, -13, -11, -1,
                          1, 11, 13, 23, 25, 35, 37}
        expected_tied = set(range(-37, 38, 2))
        require(pvals == qvals == rvals == expected_fixed,
                f"ID {idn}: fixed-entry values")
        require(uvals == vvals == expected_tied, f"ID {idn}: tied-entry values")

        vlookup = set(vvals)
        values_by_lag = [set() for _ in range(8)]
        survivors = 0
        for p, q, r, u in product(pvals, qvals, rvals, uvals):
            s = p + q + r
            numerator = 1 - s
            if numerator % 3:
                continue
            t = numerator // 3
            v = t - u
            if v not in vlookup:
                continue
            X = (p, u, v, q, u, v, r, u, v)
            require(sum(X) == 1, f"ID {idn}: row sum")
            survivors += 1

            require(t % 4 == 0 and s % 12 == 1, f"ID {idn}: row-sum residues")
            require((s * t + 3 * u * v) % 8 == 5,
                    f"ID {idn}: short-lag congruence")
            require((p * q + q * r + r * p) % 8 == 7,
                    f"ID {idn}: lag-3 pair-product congruence")

            for k in range(1, 9):
                values_by_lag[k - 1].add(paf(X, k))

        require(survivors == 33_342, f"ID {idn}: survivor count")
        summary = []
        for k, values in enumerate(values_by_lag, 1):
            require({value % 8 for value in values} == {5},
                    f"ID {idn}: residue set k={k}")
            require(not any(TARGET - value in values for value in values),
                    f"ID {idn}: exact pair k={k}")
            summary.append((k, len(values), min(values), max(values)))

        expected = [
            (1, 228, -4107, -3), (2, 228, -4107, -3),
            (3, 376, -1363, 8213), (4, 228, -4107, -3),
            (5, 228, -4107, -3), (6, 376, -1363, 8213),
            (7, 228, -4107, -3), (8, 228, -4107, -3),
        ]
        require(summary == expected, f"ID {idn}: exact value-set shape")
        if reference_sets is None:
            reference_sets = values_by_lag
        else:
            require(values_by_lag == reference_sets, "IDs 9 and 10 disagree")

        print(f"ID {idn}: 59 orbits; 3,962,336 configurations; 33,342 survivors; "
              "all eight PAF residues are 5 mod 8")


def audit_ids_2_7() -> None:
    for idn in (2, 7):
        group = GROUPS[idn]
        orbits = multiplication_orbits(group)
        orbit_index = {}
        for index, orbit in enumerate(orbits):
            for point in orbit:
                orbit_index[point] = index
        c = {
            shift: sum(orbit_index[i] == orbit_index[(i + shift) % L]
                       for i in range(L))
            for shift in range(1, L)
        }
        require(c[111] == c[222] == 222, f"ID {idn}: c(111), c(222)")
        require(max(c.values()) == 222, f"ID {idn}: max c")

        # 222 directed terms are forced +1. The other 111 directed terms form
        # 37 shift-111 3-cycles; xy+yz+zx >= -1 for signs x,y,z.
        require(222 - 37 == 185, "sharp lower-bound arithmetic")

        witness = tuple(-1 if i % 9 == 6 else 1 for i in range(L))
        require(all(witness[i] == witness[(g * i) % L]
                    for g in group for i in range(L)), f"ID {idn}: witness invariance")
        require(paf(witness, 111) == paf(witness, 222) == 185,
                f"ID {idn}: witness PAF")
        require(sum(witness) == 259, f"ID {idn}: witness row sum")

        print(f"ID {idn}: c(111)=c(222)=222; pair lower bound 222 > -2; "
              "sharp one-sequence bound 185 attained")


def main() -> None:
    try:
        audit_ids_9_10()
        audit_ids_2_7()
    except AuditFailure as exc:
        print(f"INDEPENDENT AUDIT FAILED: {exc}")
        raise SystemExit(1)
    print("INDEPENDENT AUDIT VERIFIED")


if __name__ == "__main__":
    main()
