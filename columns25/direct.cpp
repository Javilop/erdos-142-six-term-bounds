// C++20. Scan all residue masks and all progressions in 125 consecutive intervals.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = unsigned;
using Progression = std::array<int, 6>;

void check(bool ok) {
    if (!ok) throw std::logic_error("failed combinatorial check");
}

std::vector<Mask> supports() {
    std::vector<Mask> forbidden, result;
    for (int a = 0; a < 25; ++a) {
        for (int d = 1; d < 25; ++d) {
            Mask edge = 0;
            for (int j = 0; j < 6; ++j) edge |= 1u << ((a + j*d) % 25);
            forbidden.push_back(edge);
        }
    }
    for (Mask b = 0; b < (1u << 25); ++b) {
        if (std::popcount(b) < 16) continue;
        bool bad = false;
        for (Mask e : forbidden) {
            if ((b & e) == e) { bad = true; break; }
        }
        if (bad) continue;
        check(std::popcount(b) == 16);
        int omitted = 0;
        for (int i = 0; i < 5; ++i) {
            int occupied = 0;
            for (int j = 0; j < 5; ++j) occupied += (b >> (i + 5*j)) & 1u;
            check(occupied == 0 || occupied == 4);
            omitted += occupied == 0;
        }
        check(omitted == 1);
        result.push_back(b);
    }
    check(result.size() == 3125);
    return result;
}

std::array<int, 2> optimum(const std::vector<Mask>& columns, int n) {
    std::vector<Progression> aps;
    for (int d = 1; 5*d < n; ++d)
        for (int a = 0; a + 5*d < n; ++a)
            aps.push_back({a, a+d, a+2*d, a+3*d, a+4*d, a+5*d});

    int best0 = 0, best1 = 0;
    for (Mask b : columns) {
        std::vector<int> outside(n), allowed(n);
        for (int i = 0; i < n; ++i)
            allowed[i] = outside[i] = 1 - ((b >> (i % 25)) & 1u);
        for (const auto& ap : aps) {
            int holes = 0;
            for (int x : ap) holes += outside[x];
            if (holes == 1)
                for (int x : ap) allowed[x] = 0;
        }

        // Zero marks a supported site. Each surviving extra gets a distinct bit.
        constexpr Mask blocked = 1u << 30;
        std::vector<Mask> bit(n, 0);
        int count = 0;
        for (int i = 0; i < n; ++i) {
            if (allowed[i]) {
                check(count < 30);
                bit[i] = 1u << count++;
            } else if (outside[i]) bit[i] = blocked;
        }
        int gain = std::popcount(b & ((1u << (n % 25)) - 1));
        if (count <= best0 && count + gain <= best1) continue;
        std::vector<Mask> bans;
        for (const auto& ap : aps) {
            Mask needed = 0;
            for (int x : ap) needed |= bit[x];
            if (!needed) check((ap[1] - ap[0]) % 25 == 0);
            else if (!(needed & blocked)) bans.push_back(needed);
        }
        // Every nonempty ban includes all extras required to complete that AP.
        for (Mask t = 0; t < (1u << count); ++t) {
            int size = std::popcount(t);
            if (size <= best0 && size + gain <= best1) continue;
            bool ok = true;
            for (Mask q : bans) {
                if ((q & t) == q) { ok = false; break; }
            }
            if (ok) {
                best0 = std::max(best0, size);
                best1 = std::max(best1, size + gain);
            }
        }
    }
    return {best0, best1};
}

int main() {
    auto columns = supports();
    int table[25][10] = {};
    for (int n = 102; n <= 226; ++n) {
        auto [b0, b1] = optimum(columns, n);
        table[n % 25][n / 25 % 5] = b0;
        table[n % 25][5 + n / 25 % 5] = b1;
    }
    std::cout << "r,b0_0,b0_1,b0_2,b0_3,b0_4,b1_0,b1_1,b1_2,b1_3,b1_4\n";
    for (int r = 0; r < 25; ++r) {
        std::cout << r;
        for (int x : table[r]) std::cout << ',' << x;
        std::cout << '\n';
    }
}
