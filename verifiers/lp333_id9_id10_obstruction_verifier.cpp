// lp333_id9_id10_obstruction_verifier.cpp
//
// Self-contained (C++20, standard library only) verifier for a mod-8
// nine-compression obstruction to G-invariant Legendre pairs of length
// L = 333 = 9 * 37, for the multiplier subgroups labelled ID 9 and ID 10
// of (Z/333)^*. ID 7 is a fully enumerated negative control; ID 3 is
// retained only as an over-cap informational control and must be reported
// UNKNOWN rather than treated as a negative verdict.
//
// SCOPE (read this before trusting any verdict below):
//   * This concerns EXACTLY-FIXED common multipliers only: sequences with
//     a_{g i mod L} = a_i for every g in G, for a literal residue action.
//     The classical "multiplier up to translation" notion is NOT CHECKED
//     HERE. It is handled separately, in section 2 of the paper and by the
//     companion program lp333_affine_normalization_verifier.py: for IDs 2,
//     7, 9 and 10 the finite-order consistency condition forces the
//     translation into im(1 - g^-1), so every multiplier-with-translate
//     relation is translation-conjugate to an exactly-fixed one and the
//     exclusions below carry over unchanged.
//   * A positive ("EXCLUDED") verdict here excludes only G-INVARIANT
//     Legendre pairs of length 333 for that exact multiplier subgroup. It
//     says nothing about Legendre pairs of length 333 without an assumed
//     multiplier, and nothing whatsoever about the existence of a
//     Hadamard matrix of order 668 (H(668)), which is a separate,
//     strictly weaker question.
//   * "NOT_EXCLUDED_BY_THIS_MOD8_TEST" is printed only when exact control
//     value sets are available and show compatibility. Missing value-set
//     data are printed as UNKNOWN_CONTROL_ENUMERATION_CAP, never converted
//     into a negative verdict.
//
// This file independently regenerates everything from the definitions:
// it verifies subgroup-hood computationally (and refuses, fatally, to
// proceed on an invalid candidate rather than silently repairing it), it
// computes orbits, contribution vectors and the induced forced-equal
// partition of the m=9 compression positions, it exhaustively enumerates
// (exactly, via an exact meet-in-the-middle join together with an
// independent 1-D DP over group sums as a cross-check) the achievable
// compressed PAF values PAF_X(k) at ALL EIGHT nonzero compressed lags
// k = 1..8, it empirically validates the compression PAF identity, and it
// fails closed: every structural and arithmetic expectation is an
// explicit, printed check, and the program returns nonzero unless all of
// them pass.
//
// No project headers are used; only the C++ standard library.

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

constexpr int L = 333;   // sequence length
constexpr int M = 9;     // compression length
constexpr int T = L / M; // 37, number of terms folded into each compression slot

static_assert(L == M * T, "L must equal M*T");

using Vec9 = std::array<long long, M>;

// ---------------------------------------------------------------------
// Global fail-closed bookkeeping
// ---------------------------------------------------------------------

bool g_all_ok = true;

bool check(bool cond, const std::string& description) {
    if (!cond) {
        g_all_ok = false;
        std::cout << "FAILED: " << description << "\n";
    }
    return cond;
}

// ---------------------------------------------------------------------
// Basic modular helpers
// ---------------------------------------------------------------------

int mod_pos(long long a, int m) {
    long long r = a % m;
    if (r < 0) r += m;
    return static_cast<int>(r);
}

int gcd_int(int a, int b) {
    while (b != 0) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

long long vec_sum(const Vec9& v) {
    long long s = 0;
    for (int j = 0; j < M; ++j) s += v[j];
    return s;
}

std::string vec_to_string(const Vec9& v) {
    std::string s = "(";
    for (int j = 0; j < M; ++j) {
        s += std::to_string(v[j]);
        if (j + 1 < M) s += ",";
    }
    s += ")";
    return s;
}

// ---------------------------------------------------------------------
// Task 1: subgroup verification -- FAILS CLOSED (fatal on invalid input)
// ---------------------------------------------------------------------
//
// There is deliberately no fallback to "the multiplicative closure of the
// generators" here: an invalid candidate set is a fatal error, printed
// clearly, with a nonzero exit. Silently substituting a different (valid)
// group for an invalid input would make every downstream claim about
// "ID 9" or "ID 10" refer to some other, unstated group.

std::set<int> verify_subgroup_or_die(const std::string& name, const std::vector<int>& given) {
    std::cout << "[Task1] ID " << name << ": given set = {";
    for (std::size_t i = 0; i < given.size(); ++i) {
        std::cout << given[i] << (i + 1 < given.size() ? ", " : "");
    }
    std::cout << "}\n";

    std::set<int> S;
    for (int e : given) {
        if (!S.insert(e).second) {
            std::cout << "FATAL: ID " << name << ": duplicate element " << e << " in given set.\n";
            std::exit(1);
        }
    }
    if (S.count(1) == 0) {
        std::cout << "FATAL: ID " << name << ": given set does not contain 1.\n";
        std::exit(1);
    }
    for (int e : S) {
        if (e < 0 || e >= L) {
            std::cout << "FATAL: ID " << name << ": element " << e
                      << " is out of range [0," << L << ").\n";
            std::exit(1);
        }
        if (gcd_int(e, L) != 1) {
            std::cout << "FATAL: ID " << name << ": element " << e
                      << " is not coprime to " << L << " (not a unit mod " << L << ").\n";
            std::exit(1);
        }
    }
    for (int a : S) {
        for (int b : S) {
            int p = mod_pos(static_cast<long long>(a) * b, L);
            if (S.count(p) == 0) {
                std::cout << "FATAL: ID " << name << ": not closed under multiplication mod " << L
                          << ": " << a << "*" << b << " = " << p << " is not in the given set.\n";
                std::exit(1);
            }
        }
    }
    for (int a : S) {
        bool found = false;
        for (int b : S) {
            if (mod_pos(static_cast<long long>(a) * b, L) == 1) { found = true; break; }
        }
        if (!found) {
            std::cout << "FATAL: ID " << name << ": element " << a
                      << " has no multiplicative inverse within the given set.\n";
            std::exit(1);
        }
    }

    std::cout << "[Task1] ID " << name
              << ": verification PASSED (contains 1, all elements coprime to " << L
              << ", closed under multiplication, all elements invertible within the set)\n";
    std::cout << "[Task1] ID " << name << ": order |G| = " << S.size() << "\n";

    std::set<int> img9, img37;
    for (int g : S) {
        img9.insert(mod_pos(g, 9));
        img37.insert(mod_pos(g, 37));
    }
    std::cout << "[Task1] ID " << name << ": image mod 9  (size " << img9.size() << ") = {";
    {
        bool first = true;
        for (int v : img9) { std::cout << (first ? "" : ", ") << v; first = false; }
    }
    std::cout << "}\n";
    std::cout << "[Task1] ID " << name << ": image mod 37 (size " << img37.size() << ") = {";
    {
        bool first = true;
        for (int v : img37) { std::cout << (first ? "" : ", ") << v; first = false; }
    }
    std::cout << "}\n";

    return S;
}

// ---------------------------------------------------------------------
// Task 2: orbits of G on Z_L by multiplication
// ---------------------------------------------------------------------

std::vector<std::vector<int>> compute_orbits(const std::set<int>& G) {
    std::vector<bool> visited(static_cast<std::size_t>(L), false);
    std::vector<std::vector<int>> orbits;

    for (int i = 0; i < L; ++i) {
        if (visited[static_cast<std::size_t>(i)]) continue;
        std::set<int> orbitSet;
        for (int g : G) {
            long long x = (static_cast<long long>(g) * i) % L;
            orbitSet.insert(static_cast<int>(x));
        }
        std::vector<int> orbit(orbitSet.begin(), orbitSet.end());
        for (int x : orbit) visited[static_cast<std::size_t>(x)] = true;
        orbits.push_back(std::move(orbit));
    }
    return orbits;
}

// ---------------------------------------------------------------------
// Task 3: contribution vectors
// ---------------------------------------------------------------------

Vec9 contribution_vector(const std::vector<int>& orbit) {
    Vec9 c{};
    c.fill(0);
    for (int x : orbit) c[mod_pos(x, M)]++;
    return c;
}

// ---------------------------------------------------------------------
// Task 4: union-find for the induced forced-equal partition of {0,...,8}
// ---------------------------------------------------------------------

struct DSU {
    std::array<int, M> parent{};
    DSU() { for (int i = 0; i < M; ++i) parent[i] = i; }
    int find(int x) { return parent[x] == x ? x : (parent[x] = find(parent[x])); }
    void unite(int a, int b) {
        a = find(a);
        b = find(b);
        if (a != b) parent[a] = b;
    }
};

// ---------------------------------------------------------------------
// PAF helpers (generic, used both for the length-333 identity check and
// for the length-9 compressed PAF)
// ---------------------------------------------------------------------

long long paf_full(const std::vector<int>& S, int k) {
    long long sum = 0;
    for (int i = 0; i < L; ++i) sum += static_cast<long long>(S[static_cast<std::size_t>(i)]) *
                                        S[static_cast<std::size_t>(mod_pos(i + k, L))];
    return sum;
}

Vec9 compress(const std::vector<int>& S) {
    Vec9 X{};
    X.fill(0);
    for (int j = 0; j < M; ++j) {
        long long s = 0;
        for (int t = 0; t < T; ++t) s += S[static_cast<std::size_t>(j + t * M)];
        X[j] = s;
    }
    return X;
}

long long paf_compressed(const Vec9& X, int k) {
    long long sum = 0;
    for (int j = 0; j < M; ++j) sum += X[j] * X[(j + k) % M];
    return sum;
}

// ---------------------------------------------------------------------
// Group-of-orbits bookkeeping (Task 5 machinery)
// ---------------------------------------------------------------------

struct GroupInfo {
    Vec9 vec{};
    long long size = 0; // number of orbits sharing this contribution vector
};

constexpr long long kSaturateAt = (1LL << 62);

long long product_of_sizes_plus_one(const std::vector<GroupInfo>& gs) {
    long long space = 1;
    for (const auto& g : gs) {
        long long factor = g.size + 1;
        if (factor != 0 && space > kSaturateAt / factor) return kSaturateAt;
        space *= factor;
    }
    return space;
}

// Greedily balance the groups into two halves so that the product of
// (size+1) within each half is as close as possible (classic greedy
// number-partitioning heuristic: process largest factors first, always
// adding to the currently-smaller half, comparing in log-space so the
// running products themselves never need to be formed).
void split_groups_balanced(const std::vector<GroupInfo>& groups,
                            std::vector<GroupInfo>& halfA,
                            std::vector<GroupInfo>& halfB) {
    std::vector<std::size_t> order(groups.size());
    for (std::size_t i = 0; i < groups.size(); ++i) order[i] = i;
    std::sort(order.begin(), order.end(), [&](std::size_t a, std::size_t b) {
        return groups[a].size > groups[b].size;
    });

    long double logA = 0.0L;
    long double logB = 0.0L;
    for (std::size_t idx : order) {
        long double logFactor = std::log(static_cast<long double>(groups[idx].size + 1));
        if (logA <= logB) {
            halfA.push_back(groups[idx]);
            logA += logFactor;
        } else {
            halfB.push_back(groups[idx]);
            logB += logFactor;
        }
    }
}

// ---------------------------------------------------------------------
// Task 5a: EXACT survivor count via an independent 1-D DP over group
// SUMS only. This never needs to materialize a single 9-vector, so it
// stays cheap (its intermediate map is bounded by the range of
// achievable scalar sums, not by the combinatorial size of the group
// space) even for candidates whose raw enumeration space is far too
// large to enumerate vector-by-vector (billions/trillions of combos).
// It is used both to report the survivor count directly, and as a
// cross-check against the vector-level join in Task 5b whenever that
// join completes.
// ---------------------------------------------------------------------

long long exact_survivor_count(const std::vector<GroupInfo>& groups) {
    std::map<long long, long long> dp;
    dp[0] = 1;
    for (const auto& g : groups) {
        long long vsum = vec_sum(g.vec);
        std::map<long long, long long> ndp;
        for (long long k = 0; k <= g.size; ++k) {
            long long coeff = 2 * k - g.size;
            long long delta = coeff * vsum;
            for (const auto& sc : dp) {
                ndp[sc.first + delta] += sc.second;
            }
        }
        dp = std::move(ndp);
    }
    auto it = dp.find(1);
    return it == dp.end() ? 0 : it->second;
}

// ---------------------------------------------------------------------
// Task 5b: exact vector-level meet-in-the-middle join. Produces, for
// each k = 1..8, the exact SET of achievable PAF_X(k) values among all
// sum(X)==1 configurations, plus a survivor count for cross-checking
// against exact_survivor_count(). This is genuinely exhaustive (every
// achievable X is visited exactly once, deduplicated by vector), not an
// approximation -- but for some candidates (in this file, ID 3) the
// number of DISTINCT matching (half-A, half-B) vector pairs is itself
// astronomically large (order 10^10), even though both halves' raw
// generation stays small. In that case this function honestly reports
// "not available" (via MultiKResult::available = false) rather than
// silently truncating or guessing at the achievable value sets; the
// exact survivor count from the independent 1-D DP above remains valid
// and is reported regardless.
// ---------------------------------------------------------------------

struct Vec9Hash {
    std::size_t operator()(const Vec9& v) const noexcept {
        std::size_t h = 1469598103934665603ULL;
        for (long long x : v) {
            std::size_t xv = static_cast<std::size_t>(x);
            h ^= xv + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

using ComboMap = std::unordered_map<Vec9, long long, Vec9Hash>;

constexpr long long kPerHalfGenCap = 10'000'000LL;
constexpr long long kDistinctPairCap = 5'000'000LL;

struct GenCombosState {
    Vec9 cur{};
    long long leaves = 0;
    long long cap = 0;
    bool aborted = false;
};

void generate_combos_rec(const std::vector<GroupInfo>& groups, std::size_t idx,
                          GenCombosState& st, ComboMap& out) {
    if (st.aborted) return;
    if (idx == groups.size()) {
        ++st.leaves;
        if (st.leaves > st.cap) { st.aborted = true; return; }
        ++out[st.cur];
        return;
    }
    const GroupInfo& g = groups[idx];
    for (long long k = 0; k <= g.size; ++k) {
        long long coeff = 2 * k - g.size;
        for (int j = 0; j < M; ++j) st.cur[j] += coeff * g.vec[j];
        generate_combos_rec(groups, idx + 1, st, out);
        for (int j = 0; j < M; ++j) st.cur[j] -= coeff * g.vec[j];
        if (st.aborted) return;
    }
}

struct MultiKResult {
    bool available = false;
    long long survivors_joined = 0;
    std::array<std::set<long long>, 8> valuesByK{}; // index k-1 holds achievable PAF_X(k)
};

MultiKResult compute_multi_k(const std::vector<GroupInfo>& groups) {
    MultiKResult result;

    std::vector<GroupInfo> halfA, halfB;
    split_groups_balanced(groups, halfA, halfB);

    long long spaceA = product_of_sizes_plus_one(halfA);
    long long spaceB = product_of_sizes_plus_one(halfB);
    if (spaceA > kPerHalfGenCap || spaceB > kPerHalfGenCap) {
        return result; // available = false
    }

    ComboMap mapA, mapB;
    GenCombosState stA;
    stA.cap = kPerHalfGenCap;
    generate_combos_rec(halfA, 0, stA, mapA);
    if (stA.aborted) return MultiKResult{};

    GenCombosState stB;
    stB.cap = kPerHalfGenCap;
    generate_combos_rec(halfB, 0, stB, mapB);
    if (stB.aborted) return MultiKResult{};

    std::unordered_map<long long, std::vector<std::pair<Vec9, long long>>> bySumB;
    bySumB.reserve(mapB.size() * 2);
    for (const auto& vb : mapB) {
        bySumB[vec_sum(vb.first)].push_back({vb.first, vb.second});
    }

    long long distinctPairs = 0;
    for (const auto& va : mapA) {
        long long need = 1 - vec_sum(va.first);
        auto it = bySumB.find(need);
        if (it == bySumB.end()) continue;
        for (const auto& vbEntry : it->second) {
            ++distinctPairs;
            if (distinctPairs > kDistinctPairCap) {
                return MultiKResult{}; // available = false; too large to enumerate exhaustively
            }
            Vec9 X{};
            for (int j = 0; j < M; ++j) X[j] = va.first[j] + vbEntry.first[j];
            result.survivors_joined += va.second * vbEntry.second;
            for (int k = 1; k <= 8; ++k) {
                long long P = 0;
                for (int j = 0; j < M; ++j) P += X[j] * X[(j + k) % M];
                result.valuesByK[static_cast<std::size_t>(k - 1)].insert(P);
            }
        }
    }
    result.available = true;
    return result;
}

// ---------------------------------------------------------------------
// Per-ID summary and processing (Tasks 1-6)
// ---------------------------------------------------------------------

struct IDSummary {
    std::string name;
    bool isControl = false;
    long long order = 0;
    long long mod9ImageSize = 0;
    long long mod37ImageSize = 0;
    long long orbitCount = 0;
    std::map<int, int> sizeHist; // orbit size -> count
    long long distinctVectorCount = 0;
    long long enumerationSpace = 0;
    long long survivorCountDP = 0;
    MultiKResult multiK;
};

IDSummary process_id(const std::string& name, const std::vector<int>& given, bool isControl) {
    std::cout << "==================================================================\n";
    std::cout << "ID " << name << (isControl ? "  (CONTROL)" : "") << "\n";
    std::cout << "==================================================================\n";

    IDSummary summary;
    summary.name = name;
    summary.isControl = isControl;

    // ---- Task 1 ----
    std::set<int> G = verify_subgroup_or_die(name, given);
    summary.order = static_cast<long long>(G.size());
    {
        std::set<int> img9, img37;
        for (int g : G) { img9.insert(mod_pos(g, 9)); img37.insert(mod_pos(g, 37)); }
        summary.mod9ImageSize = static_cast<long long>(img9.size());
        summary.mod37ImageSize = static_cast<long long>(img37.size());
    }

    // ---- Task 2 ----
    std::vector<std::vector<int>> orbits = compute_orbits(G);
    summary.orbitCount = static_cast<long long>(orbits.size());
    {
        long long totalCovered = 0;
        for (const auto& orb : orbits) {
            summary.sizeHist[static_cast<int>(orb.size())]++;
            totalCovered += static_cast<long long>(orb.size());
        }
        check(totalCovered == L, "ID " + name + ": orbits must partition all of Z_" + std::to_string(L));
    }
    std::cout << "[Task2] ID " << name << ": orbit count = " << summary.orbitCount << "\n";
    std::cout << "[Task2] ID " << name << ": orbit-size histogram (size -> count):";
    for (const auto& kv : summary.sizeHist) std::cout << "  " << kv.first << "->" << kv.second;
    std::cout << "\n";

    // ---- Task 3 ----
    std::map<Vec9, long long> vectorCounts;
    for (const auto& orb : orbits) vectorCounts[contribution_vector(orb)]++;
    summary.distinctVectorCount = static_cast<long long>(vectorCounts.size());

    std::cout << "[Task3] ID " << name << ": distinct contribution vectors = "
              << summary.distinctVectorCount << "\n";
    for (const auto& kv : vectorCounts) {
        std::cout << "    " << vec_to_string(kv.first) << "  x " << kv.second << " orbit(s)\n";
    }

    // ---- Task 4 ----
    DSU dsu;
    std::vector<Vec9> distinctVecs;
    distinctVecs.reserve(vectorCounts.size());
    for (const auto& kv : vectorCounts) distinctVecs.push_back(kv.first);

    for (int j1 = 0; j1 < M; ++j1) {
        for (int j2 = j1 + 1; j2 < M; ++j2) {
            bool forcedEqual = true;
            for (const auto& v : distinctVecs) {
                if (v[j1] != v[j2]) { forcedEqual = false; break; }
            }
            if (forcedEqual) dsu.unite(j1, j2);
        }
    }
    std::map<int, std::vector<int>> partition;
    for (int j = 0; j < M; ++j) partition[dsu.find(j)].push_back(j);

    std::cout << "[Task4] ID " << name << ": induced forced-equal partition of {0,...,8} = ";
    {
        bool firstGroup = true;
        for (const auto& kv : partition) {
            std::cout << (firstGroup ? "" : " ") << "{";
            for (std::size_t i = 0; i < kv.second.size(); ++i) {
                std::cout << kv.second[i] << (i + 1 < kv.second.size() ? "," : "");
            }
            std::cout << "}";
            firstGroup = false;
        }
    }
    std::cout << "\n";

    // ---- Task 5 ----
    std::vector<GroupInfo> groups;
    groups.reserve(vectorCounts.size());
    for (const auto& kv : vectorCounts) groups.push_back(GroupInfo{kv.first, kv.second});

    summary.enumerationSpace = product_of_sizes_plus_one(groups);
    summary.survivorCountDP = exact_survivor_count(groups);
    summary.multiK = compute_multi_k(groups);

    std::cout << "[Task5] ID " << name << ": enumeration space (product of (group_size+1)) = "
              << summary.enumerationSpace << "\n";
    std::cout << "[Task5] ID " << name
              << ": survivor count (sum(X)==1), exact via independent 1-D group-sum DP = "
              << summary.survivorCountDP << "\n";

    if (!summary.multiK.available) {
        std::cout << "[Task5] ID " << name
                  << ": per-k achievable-value analysis UNKNOWN -- the exact vector-level "
                     "meet-in-the-middle join exceeded its safety cap (per-half generation cap "
                  << kPerHalfGenCap << ", distinct-pair cap " << kDistinctPairCap
                  << "); this can happen honestly for a control whose induced positions are "
                     "nearly independent, leaving an astronomically large number of distinct "
                     "surviving configurations even though the exact COUNT above (from the "
                     "independent 1-D DP, which never needs to enumerate vectors) remains exact "
                     "and valid.\n";
        std::cout << "[Task6] ID " << name
                  << ": pair-sum-to-(-74) check UNKNOWN for all k=1..8 (no per-k value-set data).\n";
    } else {
        check(summary.multiK.survivors_joined == summary.survivorCountDP,
              "ID " + name + ": vector-level join survivor count must match the independent 1-D DP survivor count");
        std::cout << "[Task5] ID " << name << ": join-computed survivor count = "
                  << summary.multiK.survivors_joined
                  << (summary.multiK.survivors_joined == summary.survivorCountDP ? "  (MATCHES DP)\n" : "  (MISMATCH)\n");

        std::cout << "[Task5] ID " << name << ": per-k achievable compressed PAF_X(k) values:\n";
        for (int k = 1; k <= 8; ++k) {
            const auto& vals = summary.multiK.valuesByK[static_cast<std::size_t>(k - 1)];
            std::set<int> residues;
            for (long long v : vals) residues.insert(mod_pos(v, 8));
            std::cout << "    k=" << k << ": distinct values=" << vals.size();
            if (!vals.empty()) {
                std::cout << " range=[" << *vals.begin() << "," << *vals.rbegin() << "]";
            }
            std::cout << " residues=((v mod 8)+8)%8 in {";
            {
                bool first = true;
                for (int r : residues) { std::cout << (first ? "" : ",") << r; first = false; }
            }
            std::cout << "}";
            if (!residues.empty()) {
                std::cout << " (min=" << *residues.begin() << ",max=" << *residues.rbegin() << ")";
            }
            std::cout << "\n";
        }

        // ---- Task 6 ----
        constexpr long long target = -74; // -2 * 37, required PAF_X(k)+PAF_Y(k)
        int targetMod8 = mod_pos(target, 8);
        std::cout << "[Task6] ID " << name << ": pair-sum-to-(-74) check per k (target mod 8 = "
                  << targetMod8 << "):\n";
        for (int k = 1; k <= 8; ++k) {
            const auto& vals = summary.multiK.valuesByK[static_cast<std::size_t>(k - 1)];
            bool exactFound = false;
            long long w1 = 0, w2 = 0;
            for (long long p1 : vals) {
                long long p2 = target - p1;
                if (vals.count(p2) != 0) {
                    exactFound = true;
                    w1 = p1;
                    w2 = p2;
                    break;
                }
            }
            std::set<int> residues;
            for (long long v : vals) residues.insert(mod_pos(v, 8));
            bool mod8Found = false;
            for (int r1 : residues) {
                for (int r2 : residues) {
                    if (mod_pos(r1 + r2, 8) == targetMod8) mod8Found = true;
                }
            }
            std::cout << "    k=" << k << ": exact_pair_found=" << (exactFound ? "yes" : "no");
            if (exactFound) {
                std::cout << " [compressed-PAF value-pair control: (" << w1 << "," << w2 << ")]";
            }
            std::cout << "  mod8_pair_found=" << (mod8Found ? "yes" : "no") << "\n";
        }
    }

    return summary;
}

// ---------------------------------------------------------------------
// Task 7: standalone empirical validation of the compression PAF
// identity. This identity is a generic fact about the m=9 compression of
// any +-1 sequence of length 333; it does not depend on any subgroup G,
// so it is validated once, not once per ID.
// ---------------------------------------------------------------------

bool run_compression_identity_check(long long& outChecks) {
    std::mt19937_64 rng(20260725ULL);
    std::uniform_int_distribution<int> bit(0, 1);
    constexpr int kNumTrials = 200;

    bool allPass = true;
    long long numChecks = 0;

    for (int trial = 0; trial < kNumTrials; ++trial) {
        std::vector<int> S(static_cast<std::size_t>(L));
        for (int i = 0; i < L; ++i) S[static_cast<std::size_t>(i)] = (bit(rng) == 0) ? 1 : -1;

        Vec9 X = compress(S);

        for (int k = 1; k <= 8; ++k) {
            long long lhs = paf_compressed(X, k);
            long long rhs = 0;
            for (int t = 0; t < T; ++t) rhs += paf_full(S, mod_pos(k + M * t, L));
            ++numChecks;
            if (lhs != rhs) {
                allPass = false;
                std::cout << "  MISMATCH trial=" << trial << " k=" << k
                          << " lhs=" << lhs << " rhs=" << rhs << "\n";
            }
        }
    }

    outChecks = numChecks;
    return allPass;
}

// ---------------------------------------------------------------------
// Verdict helper (Task 8)
// ---------------------------------------------------------------------

bool would_be_excluded(const IDSummary& s) {
    if (!s.multiK.available) return false;
    for (int k = 1; k <= 8; ++k) {
        const auto& vals = s.multiK.valuesByK[static_cast<std::size_t>(k - 1)];
        if (vals.empty()) return false;
        std::set<int> residues;
        for (long long v : vals) residues.insert(mod_pos(v, 8));
        if (!(residues.size() == 1 && *residues.begin() == 5)) return false;
        for (long long p1 : vals) {
            for (long long p2 : vals) {
                if (p1 + p2 == -74) return false;
            }
        }
    }
    return true;
}

} // namespace

int main() {
    std::cout << "lp333_id9_id10_obstruction_verifier: mod-8 nine-compression obstruction check\n";
    std::cout << "Scope: exactly-fixed common multipliers only; excludes only G-invariant\n";
    std::cout << "Legendre pairs for the exact multiplier group tested; says nothing about\n";
    std::cout << "H(668) existence. See file header for full scope statement.\n";

    struct Candidate {
        std::string name;
        std::vector<int> elems;
        bool isControl;
    };
    const std::vector<Candidate> candidates = {
        {"9",  {1, 73, 85, 211, 232, 286},   false},
        {"10", {1, 73, 121, 175, 196, 322},  false},
        {"7",  {1, 73, 112, 184, 223, 295},  true},
        {"3",  {1, 10, 100},                 true},
    };

    std::vector<IDSummary> summaries;
    summaries.reserve(candidates.size());
    for (const auto& c : candidates) {
        summaries.push_back(process_id(c.name, c.elems, c.isControl));
    }

    // ---- Task 7 ----
    std::cout << "==================================================================\n";
    std::cout << "[Task7] compression PAF identity check\n";
    std::cout << "==================================================================\n";
    long long identityChecks = 0;
    bool identityPass = run_compression_identity_check(identityChecks);
    std::cout << "[Task7] PAF_of_9compression(k) == sum_{t=0..36} PAF_S((k+9t) mod 333), k=1..8, "
                 "200 random +-1 sequences, seed 20260725: "
              << (identityPass ? "PASS" : "FAIL") << "  (" << identityChecks << " checks)\n";
    check(identityPass, "compression PAF identity must hold on all 200 random trials, k=1..8");

    // ---- Task 8: verdicts ----
    std::cout << "==================================================================\n";
    std::cout << "[Task8] FINAL VERDICTS\n";
    std::cout << "==================================================================\n";
    for (const auto& s : summaries) {
        bool excluded = would_be_excluded(s);
        if (!s.isControl) {
            std::cout << "ID " << s.name << " verdict: " << (excluded ? "EXCLUDED" : "NOT_EXCLUDED") << "\n";
            check(excluded, "ID " + s.name + " must be EXCLUDED (residue set {5} at all eight "
                             "compressed lags and no achievable pair summing to -74)");
        } else if (!s.multiK.available) {
            std::cout << "ID " << s.name << " verdict: UNKNOWN_CONTROL_ENUMERATION_CAP\n";
            std::cout << "  note: no mod-8 verdict is inferred from unavailable per-lag value sets; "
                         "the pinned public ledger records ID 3 as open.\n";
        } else {
            std::cout << "ID " << s.name << " verdict: NOT_EXCLUDED_BY_THIS_MOD8_TEST\n";
            check(!excluded, "control ID " + s.name +
                              " must NOT be excluded by this mod-8 test (a test that excluded "
                              "the fully enumerated negative control too would be vacuous)");
            if (s.name == "7") {
                std::cout << "  note: ID 7 is NOT excluded by this mod-8 test, but IS independently "
                             "excluded by the shift-111 direct-PB certificate documented separately "
                             "(see the paper, section 4).\n";
            }
        }
    }

    // ---- Task 9: fail-closed structural/arithmetic assertions ----
    std::cout << "==================================================================\n";
    std::cout << "[Task9] fail-closed structural and arithmetic assertions\n";
    std::cout << "==================================================================\n";

    const std::map<int, int> expectedHist = {{1, 3}, {3, 2}, {6, 54}};

    for (const auto& s : summaries) {
        if (s.name == "9" || s.name == "10") {
            check(s.order == 6, "ID " + s.name + ": order must be 6");
            check(s.orbitCount == 59, "ID " + s.name + ": orbit count must be 59");
            check(s.sizeHist == expectedHist, "ID " + s.name + ": orbit-size histogram must be 1^3 3^2 6^54");
            check(s.enumerationSpace == 3962336, "ID " + s.name + ": enumeration space must be 3962336");
            check(s.survivorCountDP == 33342, "ID " + s.name + ": survivor count must be 33342");
            check(s.multiK.available, "ID " + s.name + ": per-k value-set join must complete (not UNKNOWN)");
            if (s.multiK.available) {
                for (int k = 1; k <= 8; ++k) {
                    const auto& vals = s.multiK.valuesByK[static_cast<std::size_t>(k - 1)];
                    std::set<int> residues;
                    for (long long v : vals) residues.insert(mod_pos(v, 8));
                    check(residues.size() == 1 && !residues.empty() && *residues.begin() == 5,
                          "ID " + s.name + ": residue set at lag k=" + std::to_string(k) + " must be exactly {5}");
                    const bool longLag = (k == 3 || k == 6);
                    const std::size_t expectedCount = longLag ? 376U : 228U;
                    const long long expectedMin = longLag ? -1363LL : -4107LL;
                    const long long expectedMax = longLag ? 8213LL : -3LL;
                    check(vals.size() == expectedCount,
                          "ID " + s.name + ": value-set cardinality at lag k=" +
                          std::to_string(k) + " must match");
                    check(!vals.empty() && *vals.begin() == expectedMin && *vals.rbegin() == expectedMax,
                          "ID " + s.name + ": value-set range at lag k=" +
                          std::to_string(k) + " must match");
                }
            }
        }
    }

    for (const auto& s : summaries) {
        if (s.name == "7") {
            check(s.multiK.available, "ID 7: exact negative-control value sets must be available");
            check(s.survivorCountDP == 601116, "ID 7: survivor count must be 601116");
            if (s.multiK.available) {
                for (int k = 1; k <= 8; ++k) {
                    const auto& vals = s.multiK.valuesByK[static_cast<std::size_t>(k - 1)];
                    std::set<int> residues;
                    for (long long v : vals) residues.insert(mod_pos(v, 8));
                    check(residues == std::set<int>({1, 5}),
                          "ID 7: residues at lag k=" + std::to_string(k) + " must be {1,5}");
                    bool exactFound = false;
                    for (long long p1 : vals) {
                        if (vals.count(-74 - p1) != 0) { exactFound = true; break; }
                    }
                    check(exactFound,
                          "ID 7: exact compressed-PAF pair must reach -74 at lag k=" +
                          std::to_string(k));
                }
            }
        } else if (s.name == "3") {
            check(!s.multiK.available,
                  "ID 3: over-cap informational control must remain explicitly unavailable");
        }
    }

    if (g_all_ok) {
        std::cout << "VERIFIED: IDs 9 and 10 excluded in exactly-fixed scope\n";
        return 0;
    }
    std::cout << "VERIFICATION FAILED: one or more checks above did not pass.\n";
    return 1;
}
