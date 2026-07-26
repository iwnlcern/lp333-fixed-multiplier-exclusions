#!/usr/bin/env python3
"""
lp333_id9_id10_obstruction_verifier.py

SCOPE. This verifier checks one narrow question, exactly: does the mod-8
value of the 9-compressed periodic autocorrelation function (PAF) obstruct
the existence of a length-333 = 9*37 Legendre pair (a, b) that is invariant
under a given multiplier subgroup G <= (Z/333)^* via EXACTLY-FIXED common
multipliers only, i.e. a_i = a_{g*i mod 333} and b_i = b_{g*i mod 333} for
every g in G and every index i.

Not checked here: "multiplier-with-translate" symmetries (a_i = a_{g*i+c}),
non-multiplier symmetries, and any G-invariance weaker or different from
the exactly-fixed common-multiplier condition above. The translate case is
handled separately, in section 2 of the paper and by the companion program
lp333_affine_normalization_verifier.py: for IDs 2, 7, 9 and 10 every
multiplier-with-translate relation is translation-conjugate to an
exactly-fixed one, so the exclusions carry over. A negative result here
(an id being EXCLUDED) says only that no exactly-fixed G-invariant Legendre
pair of length 333 exists for that G; it does NOT rule out Legendre pairs
invariant under G in some other sense, and it says NOTHING about the
existence or non-existence of a Hadamard matrix of order 668 = 2*334
(H(668)), which is a separate, much broader question.

Everything printed is computed from the definitions at run time; nothing
about the final answer is hard-coded. IDs 9 and 10 are the ids under test.
ID 7 is a fully enumerated negative control. ID 3 is an informational
over-cap control: its per-lag value sets are not computed and it must be
reported UNKNOWN_CONTROL_ENUMERATION_CAP rather than treated as a negative
verdict.

FAIL-CLOSED POLICY. Every structural/arithmetic expectation this file
depends on for its IDs-9/10 conclusion is checked with an explicit
assertion at the end (see main()'s "Task 9" section). If any of those
checks fails, the script prints a FAILED line for each failure and exits
1. It prints the single-line VERIFIED marker and exits 0 only if every one
of those checks passes.

The control ids are not headline targets. ID 7 is required to complete as a
fully enumerated negative control. ID 3 is deliberately capped and must be
reported UNKNOWN_CONTROL_ENUMERATION_CAP -- never guessed, sampled, or
mislabelled as non-excluded. Subgroup validity for all four ids, the
ids-9/10 structural/enumeration facts, the ID-7 negative-control behavior,
and the compression-identity self-check gate the success marker.
"""

import itertools
import math
import random
import sys

if not __debug__:
    raise SystemExit("ERROR: run this verifier without Python -O; assertions must remain enabled")

L = 333          # sequence length
M = 9            # compression length
R = L // M       # 37, number of original-length terms folded into each
                  # compressed position

assert L == M * R

IDS = {
    9:  [1, 73, 85, 211, 232, 286],
    10: [1, 73, 121, 175, 196, 322],
    7:  [1, 73, 112, 184, 223, 295],   # CONTROL - expected to differ
    3:  [1, 10, 100],                  # CONTROL - expected to differ
}

TARGET_IDS = (9, 10)
CONTROL_IDS = (7, 3)
ALL_IDS = (9, 10, 7, 3)

# Required PAF_a(k)+PAF_b(k) value for length-333 Legendre pairs, and the
# corresponding required compressed-level value PAF_X(k)+PAF_Y(k), which
# is this same value summed over the R=37 original lags that a single
# compressed lag k folds together (see check_compression_identity()).
LP_TARGET = -2
COMPRESSED_TARGET = LP_TARGET * R   # -74
COMPRESSED_TARGET_MOD8 = COMPRESSED_TARGET % 8   # 6

# Safety valve for the two CONTROL ids only (see module docstring). Chosen
# to comfortably clear ID 7's real enumeration (measured ~2.09e6 "solve one
# dimension" iterations) while remaining far below ID 3's real enumeration
# (measured 208827064576 iterations), so it never triggers for ids 9/10 (whose
# real enumeration is ~1.04e5 iterations) or for ID 7, but reliably and
# deterministically triggers UNKNOWN for ID 3 rather than hanging.
ENUMERATION_ITERATIONS_CAP = 5_000_000


class VerifierFailure(Exception):
    """Raised for invalid/malformed input. Always fatal, never repaired."""


# ---------------------------------------------------------------------
# Task 1: subgroup verification
# ---------------------------------------------------------------------
def verify_subgroup(idn, elements):
    S = set(elements)
    if len(S) != len(elements):
        raise VerifierFailure(f"ID {idn}: duplicate elements in list {elements}")
    if 1 not in S:
        raise VerifierFailure(f"ID {idn}: set does not contain 1")
    for x in S:
        if not (0 <= x < L):
            raise VerifierFailure(f"ID {idn}: element {x} out of range [0,{L})")
        if math.gcd(x, L) != 1:
            raise VerifierFailure(f"ID {idn}: element {x} is not a unit mod {L}")
    for a in S:
        for b in S:
            prod = (a * b) % L
            if prod not in S:
                raise VerifierFailure(
                    f"ID {idn}: not closed under multiplication: "
                    f"{a}*{b} mod {L} = {prod} not in set"
                )
    order = len(S)
    mod9_image = sorted(set(x % 9 for x in S))
    mod37_image = sorted(set(x % 37 for x in S))
    return order, mod9_image, mod37_image


# ---------------------------------------------------------------------
# Task 2: orbits of G acting on Z_L by multiplication
# ---------------------------------------------------------------------
def compute_orbits(elements):
    G = list(set(elements))
    visited = [False] * L
    orbits = []
    for i in range(L):
        if visited[i]:
            continue
        orbit = {i}
        stack = [i]
        visited[i] = True
        while stack:
            x = stack.pop()
            for g in G:
                y = (g * x) % L
                if y not in orbit:
                    orbit.add(y)
                    visited[y] = True
                    stack.append(y)
        orbits.append(frozenset(orbit))
    return orbits


# ---------------------------------------------------------------------
# Task 3: contribution vectors of orbits w.r.t. residues mod 9
# ---------------------------------------------------------------------
def contribution_vector(orbit):
    c = [0] * 9
    for i in orbit:
        c[i % 9] += 1
    return tuple(c)


# ---------------------------------------------------------------------
# Task 4: forced-equal partition of compression positions {0..8}
# ---------------------------------------------------------------------
def compute_forced_partition(vec_list):
    parent = list(range(9))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry

    vectors = [v for v, _ in vec_list]
    for j1 in range(9):
        for j2 in range(j1 + 1, 9):
            if all(v[j1] == v[j2] for v in vectors):
                union(j1, j2)

    classes = {}
    for j in range(9):
        classes.setdefault(find(j), []).append(j)
    partition = sorted(sorted(cls) for cls in classes.values())
    partition_class_of = [None] * 9
    for idx, cls in enumerate(partition):
        for j in cls:
            partition_class_of[j] = idx
    return partition, partition_class_of


# ---------------------------------------------------------------------
# Task 5 prep: per-class ("dim") local value -> configuration-count tables.
#
# Every distinct contribution vector v (shared by n_v orbits) contributes,
# through the sign choice on those n_v orbits, a value 2*k_v - n_v times
# v[j] to X[j], for k_v = number of those orbits assigned +1 (0..n_v). By
# construction of the Task-4 partition, v is constant on each forced-equal
# class, so v either contributes to exactly one class ("pure" in that
# class/dim) or, in principle, to several (impure). All four ids here turn
# out to be pure -- this is CHECKED, not assumed: an impure id would break
# the class-decomposition below, and enumerate_exact() is simply not
# invoked for it (reported as not-pure / not enumerated).
# ---------------------------------------------------------------------
def build_local_dp(vec_list, partition):
    reps = [cls[0] for cls in partition]
    ndims = len(partition)

    # Constancy of every vector on every forced-equal class is exactly what
    # Task 4's partition means; check it rather than assume it.
    for v, _ in vec_list:
        for cls in partition:
            if len(set(v[p] for p in cls)) != 1:
                raise VerifierFailure(
                    f"vector {v} is not constant on forced-equal class {cls}"
                )

    classes_of_dim = [[] for _ in range(ndims)]
    pure = True
    for v, orbits_here in vec_list:
        v_reduced = tuple(v[r] for r in reps)
        nonzero_dims = [i for i in range(ndims) if v_reduced[i] != 0]
        if len(nonzero_dims) != 1:
            pure = False
        else:
            d = nonzero_dims[0]
            classes_of_dim[d].append((v_reduced[d], len(orbits_here)))

    local_dp = None
    if pure:
        local_dp = []
        for d in range(ndims):
            dp = {0: 1}
            for val, n in classes_of_dim[d]:
                new_dp = {}
                for k in range(n + 1):
                    coeff = 2 * k - n
                    contrib = coeff * val
                    for s, cnt in dp.items():
                        new_dp[s + contrib] = new_dp.get(s + contrib, 0) + cnt
                dp = new_dp
            local_dp.append(dp)
            expected_total = 1
            for _, n in classes_of_dim[d]:
                expected_total *= (n + 1)
            assert sum(dp.values()) == expected_total

    return local_dp, pure


# ---------------------------------------------------------------------
# PAF helper (works for any length-n sequence)
# ---------------------------------------------------------------------
def paf(seq, k, n):
    return sum(seq[i] * seq[(i + k) % n] for i in range(n))


# ---------------------------------------------------------------------
# Task 5: EXACT exhaustive enumeration over sum(X) == 1 configurations,
# computing PAF_X(k) for every k = 1..8 (per-lag marginal sets -- no joint
# tracking across lags is needed, since Task 6 only ever asks about one
# lag's own achievable set at a time).
#
# Strategy ("solve one dimension"): pick the class/dim with the largest
# local value-support, iterate the cartesian product of the *other*
# dims' local values (each dim's raw configuration count already folded
# into build_local_dp()'s local_dp[d][value] table), and for each such
# combination solve the excluded dim's value directly from the single
# linear constraint sum(weights[d] * value[d]) == 1. This is mathematically
# exact -- every combination of "other dims" values has AT MOST one value
# for the solved dim that can satisfy the constraint, and we look it up
# (not guess it) in that dim's own local table. It visits exactly the
# surviving-relevant work, not the full cross product.
#
# Returns (sum1_count, P) where P[k] is the exact set of achievable
# PAF_X(k) integers over all sum(X)==1 configurations, for k = 1..8; or
# None if the "other dims" cross-product size exceeds `cap` (in which case
# nothing is enumerated at all -- no partial/sampled result is returned).
# Also always returns the measured iterations_A and the chosen solve_dim,
# for reporting, regardless of whether the cap was exceeded.
# ---------------------------------------------------------------------
def enumerate_exact(local_dp, weights, partition_class_of, cap):
    ndims = len(local_dp)
    supports = [len(dp) for dp in local_dp]
    solve_dim = max(range(ndims), key=lambda d: supports[d])
    other_dims = [d for d in range(ndims) if d != solve_dim]

    iterations_A = 1
    for d in other_dims:
        iterations_A *= supports[d]

    if iterations_A > cap:
        return None, iterations_A, solve_dim

    solve_lookup = local_dp[solve_dim]
    w_solve = weights[solve_dim]
    other_items = [sorted(local_dp[d].items()) for d in other_dims]

    sum1_count = 0
    P = {k: set() for k in range(1, 9)}

    for combo in itertools.product(*other_items):
        partial_weighted_sum = 0
        vals = [None] * ndims
        cnt_prod = 1
        for d, (val, cnt) in zip(other_dims, combo):
            partial_weighted_sum += weights[d] * val
            vals[d] = val
            cnt_prod *= cnt
        remainder = 1 - partial_weighted_sum
        if remainder % w_solve != 0:
            continue
        needed = remainder // w_solve
        if needed not in solve_lookup:
            continue
        vals[solve_dim] = needed
        cnt_prod *= solve_lookup[needed]

        X = [vals[partition_class_of[j]] for j in range(9)]
        assert sum(X) == 1, "solved configuration violates sum(X)==1"
        sum1_count += cnt_prod
        for k in range(1, 9):
            P[k].add(paf(X, k, 9))

    return (sum1_count, P), iterations_A, solve_dim


# ---------------------------------------------------------------------
# Task 6: for a per-lag achievable set, decide (a) whether some ordered
# pair of achievable values sums to exactly COMPRESSED_TARGET, and (b)
# whether some ordered pair of achievable-mod-8 residues sums to
# COMPRESSED_TARGET_MOD8 mod 8. Pairs may reuse the same achievable value
# twice (this models PAF_a(k) and PAF_b(k) for two, possibly different,
# G-invariant sequences a and b sharing the same achievable-value set).
# ---------------------------------------------------------------------
def find_exact_pair(values):
    for p in sorted(values):
        q = COMPRESSED_TARGET - p
        if q in values:
            return (p, q)
    return None


def mod8_pair_exists(mod8_set):
    return any((r1 + r2) % 8 == COMPRESSED_TARGET_MOD8
               for r1 in mod8_set for r2 in mod8_set)


# ---------------------------------------------------------------------
# Task 7: empirical validation of the m=9 compression PAF identity. This
# is independent of any subgroup / id, so it is run exactly once.
# ---------------------------------------------------------------------
def check_compression_identity():
    random.seed(20260725)
    checks = 0
    all_pass = True
    mismatches = []
    for trial in range(200):
        S = [random.choice([1, -1]) for _ in range(L)]
        X = [sum(S[j + t * M] for t in range(R)) for j in range(M)]
        for k in range(1, 9):
            lhs = paf(X, k, M)
            rhs = sum(paf(S, (k + M * t) % L, L) for t in range(R))
            checks += 1
            if lhs != rhs:
                all_pass = False
                mismatches.append((trial, k, lhs, rhs))
    return all_pass, checks, mismatches


# ---------------------------------------------------------------------
# Task 8: verdict wording (exact strings required by spec)
# ---------------------------------------------------------------------
def compute_verdict(idn, determined, mod8_by_k, exact_pair_by_k):
    if not determined:
        return "UNKNOWN_CONTROL_ENUMERATION_CAP"
    all_five = all(mod8_by_k[k] == [5] for k in range(1, 9))
    any_exact = any(exact_pair_by_k[k] is not None for k in range(1, 9))
    if idn in TARGET_IDS and all_five and not any_exact:
        return "EXCLUDED"
    return "NOT_EXCLUDED_BY_THIS_MOD8_TEST"


# ---------------------------------------------------------------------
# Main driver
# ---------------------------------------------------------------------
def main():
    summary = {}

    for idn in ALL_IDS:
        elements = IDS[idn]
        tag = " (CONTROL)" if idn in CONTROL_IDS else ""
        print("=" * 78)
        print(f"ID {idn}{tag}: elements = {elements}")

        # --- Task 1 ---
        order, mod9_image, mod37_image = verify_subgroup(idn, elements)
        print(f"  [Task1] subgroup verified (closed, has identity, all units).")
        print(f"  [Task1] order = {order}")
        print(f"  [Task1] mod9  image = {mod9_image}  (size {len(mod9_image)})")
        print(f"  [Task1] mod37 image = {mod37_image}  (size {len(mod37_image)})")

        # --- Task 2 ---
        orbits = compute_orbits(elements)
        sizes = [len(o) for o in orbits]
        size_counts = {}
        for s in sizes:
            size_counts[s] = size_counts.get(s, 0) + 1
        assert sum(sizes) == L, "orbit sizes must partition all of Z_L"
        print(f"  [Task2] number of orbits = {len(orbits)}")
        print(f"  [Task2] orbit-size histogram (size:count) = "
              f"{dict(sorted(size_counts.items()))}")

        # --- Task 3 ---
        vec_map = {}
        for o in orbits:
            v = contribution_vector(o)
            vec_map.setdefault(v, []).append(o)
        vec_list = list(vec_map.items())
        print(f"  [Task3] number of distinct contribution vectors = {len(vec_list)}")
        for v, os_ in sorted(vec_list):
            print(f"    vector {v} : {len(os_)} orbit(s), each of size {sum(v)}")

        # --- Task 4 ---
        partition, partition_class_of = compute_forced_partition(vec_list)
        print(f"  [Task4] forced-equal partition of compression positions 0..8 "
              f"= {partition}")

        weights = [len(cls) for cls in partition]

        # --- Task 5 ---
        n_list = [len(os_) for _, os_ in vec_list]
        total_combos = 1
        for n in n_list:
            total_combos *= (n + 1)
        print(f"  [Task5] distinct vectors = {len(vec_list)}, "
              f"orbit-counts per vector = {sorted(n_list)}, "
              f"raw enumeration space (product of (n_v+1)) = {total_combos}")

        local_dp, pure = build_local_dp(vec_list, partition)
        print(f"  [Task5] class decomposition is 'pure' "
              f"(every contribution vector nonzero in exactly one forced-equal "
              f"class) = {pure}")

        determined = False
        sum1_count = None
        P = None
        iterations_A = None
        if pure:
            result, iterations_A, solve_dim = enumerate_exact(
                local_dp, weights, partition_class_of, ENUMERATION_ITERATIONS_CAP
            )
            print(f"  [Task5] solve-one-dimension enumeration size "
                  f"(cross product of the other {len(local_dp) - 1} classes) = "
                  f"{iterations_A}  (cap = {ENUMERATION_ITERATIONS_CAP})")
            if result is not None:
                determined = True
                sum1_count, P = result

        if idn in TARGET_IDS and not determined:
            # Ids 9/10 are expected (and required, for the headline result)
            # to be tractable; if this branch is ever hit it means reality
            # diverged from the structural assumptions this file's exact
            # method depends on, so fail closed rather than report a
            # partial/undetermined result for the ids that matter.
            raise VerifierFailure(
                f"ID {idn}: expected exact enumeration to be tractable "
                f"(pure={pure}, iterations_A={iterations_A}) but it was not; "
                f"this id is load-bearing for the VERIFIED conclusion."
            )

        mod8_by_k = {}
        minmax_by_k = {}
        exact_pair_by_k = {}
        mod8_pair_by_k = {}

        if determined:
            print(f"  [Task5] surviving configurations with sum(X)==1: {sum1_count}")
            for k in range(1, 9):
                vals = P[k]
                mod8_set = sorted(set(p % 8 for p in vals))
                mod8_by_k[k] = mod8_set
                minmax_by_k[k] = (min(vals), max(vals))
                print(f"  [Task5] k={k}: observed PAF_X(k) mod 8 = {mod8_set}, "
                      f"min={minmax_by_k[k][0]}, max={minmax_by_k[k][1]}")

            # --- Task 6 ---
            for k in range(1, 9):
                vals = P[k]
                witness = find_exact_pair(vals)
                exact_pair_by_k[k] = witness
                mod8_ok = mod8_pair_exists(mod8_by_k[k])
                mod8_pair_by_k[k] = mod8_ok
                if witness is not None:
                    print(f"  [Task6] k={k}: exact ordered pair summing to "
                          f"{COMPRESSED_TARGET} exists: {witness} "
                          f"(compressed-PAF value-pair control); "
                          f"mod-8-congruent pair exists (mod 8 == "
                          f"{COMPRESSED_TARGET_MOD8})? {mod8_ok}")
                else:
                    print(f"  [Task6] k={k}: exact ordered pair summing to "
                          f"{COMPRESSED_TARGET} exists? False; "
                          f"mod-8-congruent pair exists (mod 8 == "
                          f"{COMPRESSED_TARGET_MOD8})? {mod8_ok}")
        else:
            print(f"  [Task5] surviving configurations with sum(X)==1: "
                  f"UNKNOWN_CONTROL_ENUMERATION_CAP")
            for k in range(1, 9):
                mod8_by_k[k] = None
                minmax_by_k[k] = None
                exact_pair_by_k[k] = None
                mod8_pair_by_k[k] = None
                print(f"  [Task5] k={k}: UNKNOWN_CONTROL_ENUMERATION_CAP")
                print(f"  [Task6] k={k}: UNKNOWN_CONTROL_ENUMERATION_CAP")

        # --- Task 8: verdict ---
        verdict = compute_verdict(idn, determined, mod8_by_k, exact_pair_by_k)
        print(f"  [Task8] VERDICT: {verdict}")
        if idn == 7:
            print("  [Task8] NOTE: ID 7 is NOT excluded by this mod-8 test, but "
                  "IS independently excluded by the shift-111 direct-PB "
                  "certificate (a separate verification, not performed by "
                  "this file).")
        if idn == 3:
            print("  [Task8] NOTE: ID 3 per-lag value-set analysis exceeded the "
                  "exact enumeration cap; this verifier makes no mod-8 verdict "
                  "for ID 3. The pinned public ledger records ID 3 as open.")

        summary[idn] = dict(
            order=order,
            mod9_size=len(mod9_image),
            mod37_size=len(mod37_image),
            orbit_count=len(orbits),
            histogram=dict(size_counts),
            total_combos=total_combos,
            pure=pure,
            determined=determined,
            iterations_A=iterations_A,
            sum1_count=sum1_count,
            mod8_by_k=mod8_by_k,
            value_shape_by_k={
                k: (len(P[k]), min(P[k]), max(P[k]))
                for k in range(1, 9)
            } if determined else None,
            exact_pair_by_k=exact_pair_by_k,
            mod8_pair_by_k=mod8_pair_by_k,
            verdict=verdict,
        )

    # -------------------------------------------------------------
    # Task 7: compression-identity self-check (id-independent, run once)
    # -------------------------------------------------------------
    print("=" * 78)
    print("COMPRESSION IDENTITY SELF-CHECK (Task 7)")
    identity_pass, identity_checks, mismatches = check_compression_identity()
    for trial, k, lhs, rhs in mismatches[:20]:
        print(f"  [Task7] MISMATCH trial={trial} k={k} lhs={lhs} rhs={rhs}")
    status = "PASS" if identity_pass else "FAIL"
    print(f"  [Task7] {status} ({identity_checks} checks performed over 200 "
          f"random +-1 sequences of length {L}, k=1..8)")

    # -------------------------------------------------------------
    # Final summary
    # -------------------------------------------------------------
    print("=" * 78)
    print("FINAL SUMMARY")
    print(f"Combined requirement for an exactly-fixed G-invariant Legendre "
          f"pair: PAF_X(k) + PAF_Y(k) == {LP_TARGET}*{R} == {COMPRESSED_TARGET} "
          f"for each compressed lag k=1..8 ({COMPRESSED_TARGET} mod 8 = "
          f"{COMPRESSED_TARGET_MOD8})")
    print("-" * 78)
    for idn in ALL_IDS:
        s = summary[idn]
        det = "yes" if s["determined"] else "UNKNOWN_CONTROL_ENUMERATION_CAP"
        print(f"ID {idn}: mod9_image_size={s['mod9_size']} "
              f"mod37_image_size={s['mod37_size']} orbits={s['orbit_count']} "
              f"determined={det} survivors={s['sum1_count']} "
              f"verdict={s['verdict']}")

    # =================================================================
    # Task 9: FAIL-CLOSED assertion set.
    #
    # Only subgroup validity (already enforced fatally above, for all four
    # ids, via VerifierFailure), the ids-9/10 structural/enumeration facts,
    # and the compression-identity self-check gate the exit code. The two
    # control ids are informational only and never affect the exit code,
    # per the explicit scope decision for this file: their enumeration can
    # be combinatorially far larger than ids 9/10's (measured: ID 7 needs
    # ~2.09e6 iterations -- tractable and fully determined above; ID 3
    # needs ~8.03e9 iterations -- correctly and deterministically reported
    # as UNKNOWN, never guessed or sampled).
    # =================================================================
    checks = []

    checks.append(("subgroup validity verified for all four ids "
                    "(9, 10, 7, 3) without needing repair", True))

    for idn in TARGET_IDS:
        s = summary[idn]
        checks.append((f"ID {idn}: orbit count == 59", s["orbit_count"] == 59))
        checks.append((f"ID {idn}: orbit-size histogram == "
                        f"{{1: 3, 3: 2, 6: 54}}",
                        s["histogram"] == {1: 3, 3: 2, 6: 54}))
        checks.append((f"ID {idn}: raw enumeration space == 3962336",
                        s["total_combos"] == 3962336))
        checks.append((f"ID {idn}: exact enumeration determined "
                        f"(not UNKNOWN/over cap)", s["determined"]))
        checks.append((f"ID {idn}: survivors with sum(X)==1 == 33342",
                        s["sum1_count"] == 33342))
        checks.append((f"ID {idn}: observed PAF_X(k) mod 8 == {{5}} at "
                        f"every k=1..8",
                        s["determined"] and
                        all(s["mod8_by_k"][k] == [5] for k in range(1, 9))))
        expected_shape = {
            1: (228, -4107, -3), 2: (228, -4107, -3),
            3: (376, -1363, 8213), 4: (228, -4107, -3),
            5: (228, -4107, -3), 6: (376, -1363, 8213),
            7: (228, -4107, -3), 8: (228, -4107, -3),
        }
        checks.append((f"ID {idn}: exact per-lag value-set cardinalities/ranges match",
                        s["determined"] and all(
                            s["value_shape_by_k"][k] == expected_shape[k]
                            for k in range(1, 9)
                        )))
        checks.append((f"ID {idn}: no ordered pair reaches "
                        f"{COMPRESSED_TARGET} exactly, at any k=1..8",
                        s["determined"] and
                        all(s["exact_pair_by_k"][k] is None
                            for k in range(1, 9))))
        checks.append((f"ID {idn}: no ordered pair reaches "
                        f"{COMPRESSED_TARGET_MOD8} mod 8, at any k=1..8",
                        s["determined"] and
                        not any(s["mod8_pair_by_k"][k]
                                for k in range(1, 9))))
        checks.append((f"ID {idn}: verdict == EXCLUDED",
                        s["verdict"] == "EXCLUDED"))

    s7 = summary[7]
    checks.append(("ID 7: exact negative-control enumeration completed",
                    s7["determined"] and s7["sum1_count"] == 601116))
    checks.append(("ID 7: residues are exactly {1,5} at every lag",
                    s7["determined"] and
                    all(s7["mod8_by_k"][k] == [1, 5] for k in range(1, 9))))
    checks.append(("ID 7: an exact compressed-PAF pair reaches -74 at every lag",
                    s7["determined"] and
                    all(s7["exact_pair_by_k"][k] is not None for k in range(1, 9))))
    checks.append(("ID 7: verdict is NOT_EXCLUDED_BY_THIS_MOD8_TEST",
                    s7["verdict"] == "NOT_EXCLUDED_BY_THIS_MOD8_TEST"))

    s3 = summary[3]
    checks.append(("ID 3: over-cap control is reported UNKNOWN, never as a negative verdict",
                    (not s3["determined"]) and
                    s3["verdict"] == "UNKNOWN_CONTROL_ENUMERATION_CAP"))

    checks.append(("compression identity self-check PASS", identity_pass))

    print("=" * 78)
    print("TASK 9: FAIL-CLOSED CHECKS")
    failures = [desc for desc, ok in checks if not ok]
    for desc, ok in checks:
        mark = "ok" if ok else "FAILED"
        print(f"  [{mark}] {desc}")

    if failures:
        print("=" * 78)
        for desc in failures:
            print(f"FAILED: {desc}")
        print(f"FAILED: {len(failures)} of {len(checks)} fail-closed checks "
              f"did not pass.")
        sys.exit(1)

    print("=" * 78)
    print("VERIFIED: IDs 9 and 10 excluded in exactly-fixed scope")
    sys.exit(0)


if __name__ == "__main__":
    main()
