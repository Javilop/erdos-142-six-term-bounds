// C++20. Recompute the interval bounds without any precomputed input.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Masks = std::vector<Mask>;
using Sites = std::vector<int>;

void check(bool ok, const char* message) {
    if (!ok) throw std::logic_error(message);
}

constexpr Mask bit(int i) { return Mask{1} << i; }

bool avoids(Mask chosen, const Masks& forbidden) {
    for (Mask edge : forbidden)
        if ((chosen & edge) == edge) return false;
    return true;
}

// The empty mask is allowed. Only used for small ground sets.
int enumerate(int n, const Masks& forbidden) {
    check(n < 25, "small enumeration too large");
    int best = 0;
    for (Mask m = 0; m < bit(n); ++m)
        if (std::popcount(m) > best && avoids(m, forbidden))
            best = std::popcount(m);
    return best;
}

int column(int n) {
    Masks aps;
    for (int d = 1; 5*d < n; ++d)
        for (int a = 0; a + 5*d < n; ++a) {
            Mask edge = 0;
            for (int j = 0; j < 6; ++j) edge |= bit(a + j*d);
            aps.push_back(edge);
        }
    return enumerate(n, aps);
}

// A search over at most 51 sites in one class modulo 5. The lists store
// each forbidden set with its incident site removed.
struct Search {
    std::array<Masks, 51> incident;
    int best = 0;

    void forbid(Mask edge) {
        for (Mask m = edge; m; m &= m-1) {
            int i = std::countr_zero(m);
            incident[i].push_back(edge ^ bit(i));
        }
    }

    void visit(Mask chosen, Mask available) {
        int size = std::popcount(chosen);
        best = std::max(best, size);
        // Branch on the first additional site. Earlier sites stay excluded.
        while (size + std::popcount(available) > best) {
            int i = std::countr_zero(available);
            available ^= bit(i);
            Mask next = available;
            bool valid = true;
            for (Mask others : incident[i]) {
                Mask missing = others & ~chosen;
                if (!missing) { valid = false; break; }
                if (std::has_single_bit(missing)) next &= ~missing;
            }
            if (valid) visit(chosen | bit(i), next);
        }
    }
};

// For a class 5x+i, n is the number of x's and m selects residues of x
// modulo 5. Count arbitrary columns at capacity, then bound fixed extras.
int local_bound(int n, int m, const std::array<int, 18>& capacity) {
    int weight = 0;
    for (int r = 0; r < 5; ++r)
        if (m & bit(r)) weight += capacity[(n + 4 - r)/5];
    Sites extra;
    for (int x = 0; x < n; ++x)
        if (!(m & bit(x%5))) extra.push_back(x);
    check(extra.size() <= 51, "local search too large");

    // Ordering only affects the runtime.
    std::sort(extra.begin(), extra.end(), [n](int a, int b) {
        return std::abs(n-1-2*a) < std::abs(n-1-2*b);
    });
    Masks label(n);
    for (int j = 0; j < int(extra.size()); ++j) label[extra[j]] = bit(j);
    Search search;
    for (int d = 1; 5*d < n; ++d)
        for (int a = 0; a + 5*d < n; ++a) {
            Mask edge = 0;
            for (int j = 0; j < 6; ++j) edge |= label[a + j*d];
            if (edge) search.forbid(edge);
        }
    search.visit(0, bit(int(extra.size())) - 1);
    return weight + search.best;
}

Masks supports() {
    Masks edges, result;
    for (int d = 1; d < 25; ++d)
        for (int a = 0; a < 25; ++a) {
            Mask edge = 0;
            for (int j = 0; j < 6; ++j) edge |= bit((a + j*d)%25);
            edges.push_back(edge);
        }
    // Smaller forbidden sets first, then remove repetitions.
    std::sort(edges.begin(), edges.end(), [](Mask a, Mask b) {
        if (std::popcount(a) != std::popcount(b))
            return std::popcount(a) < std::popcount(b);
        return a < b;
    });
    edges.erase(std::unique(edges.begin(), edges.end()), edges.end());
    for (Mask s = 0; s < bit(25); ++s) {
        if (std::popcount(s) < 14 || !avoids(s, edges)) continue;
        check(std::popcount(s) <= 16, "unexpectedly large support");
        result.push_back(s);
    }
    return result;
}

using AP = std::array<int, 6>;

std::vector<AP> progressions(int N) {
    std::vector<AP> result;
    for (int d = 1; 5*d < N; ++d) {
        if (d%25 == 0) continue;
        for (int a = 0; a + 5*d < N; ++a)
            result.push_back({a, a+d, a+2*d, a+3*d, a+4*d, a+5*d});
    }
    return result;
}

// For each site x, record the residue masks of the other five sites of
// each actual progression through x of step not divisible by 25.
std::vector<Masks> completions(int N, const std::vector<AP>& aps) {
    std::vector<Masks> result(N);
    for (const AP& ap : aps)
        for (int x : ap) {
            Mask rest = 0;
            for (int y : ap) if (x != y) rest |= bit(y%25);
            result[x].push_back(rest);
        }
    return result;
}

// When e is absent, any two surviving sites in e might be the endpoints
// of a progression whose four interior sites belong to arbitrary columns.
int endpoints(Mask support, const Sites& sites) {
    int n = int(sites.size());
    check(n <= 6, "unexpected number of endpoint candidates");
    Masks forbidden;
    for (int i = 0; i < n; ++i)
        for (int j = i+1; j < n; ++j) {
            int d = (sites[j] - sites[i])/5;
            if (d%5 == 0) continue;
            Mask middle = 0;
            for (int k = 1; k <= 4; ++k) middle |= bit((sites[i]+k*d)%25);
            if ((middle & support) == middle)
                forbidden.push_back(bit(i) | bit(j));
        }
    return enumerate(n, forbidden);
}

// For a fixed subset of the candidates in the missing class, hard-wire
// those sites. Count which sites in each present class are still possible
// as single extras. The full class bound remains valid as well.
int refine(int N, Mask s, int missing, const Sites& candidates,
           const std::array<int, 5>& weight, const std::array<int, 5>& bound,
           const std::vector<AP>& aps) {
    // A branch bounded by 226 cannot affect either claimed upper bound.
    int best = 226;
    int base = 0;
    for (int b : bound) base += b;
    for (Mask t = 0; t < bit(int(candidates.size())); ++t) {
        if (base + std::popcount(t) <= best) continue;
        std::array<bool, 420> inside{}, blocked{};
        for (int x = 0; x < N; ++x) inside[x] = (s & bit(x%25)) != 0;
        for (Mask u = t; u; u &= u-1)
            inside[candidates[std::countr_zero(u)]] = true;
        bool valid = true;
        for (const AP& ap : aps) {
            int outside = -1;
            for (int x : ap) {
                if (inside[x]) continue;
                if (outside >= 0) { outside = -2; break; }
                outside = x;
            }
            if (outside == -1) { valid = false; break; }
            if (outside >= 0) blocked[outside] = true;
        }
        if (!valid) continue;
        std::array<int, 5> limit = weight;
        for (int x = 0; x < N; ++x)
            if (x%5 != missing && !inside[x] && !blocked[x]) ++limit[x%5];
        int value = std::popcount(t);
        for (int i = 0; i < 5; ++i) value += std::min(limit[i], bound[i]);
        best = std::max(best, value);
    }
    return best;
}

struct Result {
    int count = 0;
    int first = 0;
    int refined = 0;
};

int main() {
    std::array<int, 18> capacity{};
    for (int n : {16, 17}) capacity[n] = column(n);
    check(capacity[16] == 13 && capacity[17] == 14, "column capacities");

    int local[85][32] = {};
    for (int n : {83, 84})
        for (int m = 1; m < 31; ++m)
            if (std::popcount(unsigned(m)) >= 2)
                local[n][m] = local_bound(n, m, capacity);

    Masks all = supports();
    std::cout << "N,classes,supports,first,refined\n";
    for (int N : {419, 420}) {
        const auto aps = progressions(N);
        const auto through = completions(N, aps);
        std::map<std::string, Result> table;
        for (Mask s : all) {
            std::string shape;
            int missing = -1;
            int total = 0;
            std::array<int, 5> weight{}, bound{};
            for (int i = 0; i < 5; ++i) {
                int m = 0;
                for (int r = 0; r < 5; ++r) {
                    int u = i + 5*r;
                    if (s & bit(u)) {
                        m |= 1 << r;
                        weight[i] += capacity[(N + 24 - u)/25];
                    }
                }
                if (m == 0) missing = i;
                else shape += char('0' + std::popcount(unsigned(m)));
                bound[i] = local[(N+4-i)/5][m];
            }
            Sites candidates;
            if (missing == -1) {
                check(std::popcount(s) == 14, "all classes represented");
                shape = "all";
                for (int w : weight) total += w;
                for (int x = 0; x < N; ++x)
                    if (!(s & bit(x%25)) && avoids(s, through[x]))
                        candidates.push_back(x);
                total += int(candidates.size());
            } else {
                std::sort(shape.begin(), shape.end());
                check(shape.size() == 4 && shape.front() >= '2', "class sizes");
                for (int x = missing; x < N; x += 5)
                    if (avoids(s, through[x])) candidates.push_back(x);
                for (int b : bound) total += b;
                total += endpoints(s, candidates);
            }
            Result& r = table[shape];
            ++r.count;
            r.first = std::max(r.first, total);
            if (total > 226) {
                check(missing != -1, "refinement needs a missing class");
                total = refine(N, s, missing, candidates, weight, bound, aps);
            }
            r.refined = std::max(r.refined, total);
        }
        check(table.size() == 5, "shape count");
        for (const auto& [shape, r] : table) {
            check(r.first <= 229, "first bound exceeded");
            check(r.refined <= (N == 419 ? 227 : 228), "refined bound exceeded");
            std::cout << N << ',' << shape << ',' << r.count
                      << ',' << r.first << ',' << r.refined << '\n';
        }
    }
}
