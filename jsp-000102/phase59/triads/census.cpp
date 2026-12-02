#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>

struct Census {
    int maximum = 0;
    std::array<std::uint64_t, 9> histogram{};
};

int main() {
    std::map<std::array<int,3>,Census> result;
    std::array<int,8> edges;
    while (std::cin >> edges[0]) {
        for (int i = 1; i < 8; ++i) {
            if (!(std::cin >> edges[i])) return 2;
        }
        std::array<int,128> incident{};
        for (int j = 0; j < 8; ++j) {
            int v = edges[j] / 8, d = edges[j] % 8;
            assert(v < 128 && d < 7 && !(v & (1 << d)));
            incident[v] |= 1 << j;
            incident[v ^ (1 << d)] |= 1 << j;
        }
        for (unsigned i = 0; i < 128; ++i) {
            for (unsigned j = i+1; j < 128; ++j) {
                for (unsigned k = j+1; k < 128; ++k) {
                    std::array<int,3> distances{
                        std::popcount(i^j), std::popcount(j^k), std::popcount(k^i)};
                    std::sort(distances.begin(),distances.end());
                    auto& row = result[distances];
                    int hit = std::popcount(unsigned(incident[i] ^ incident[j] ^ incident[k]));
                    row.maximum = std::max(row.maximum,hit);
                    ++row.histogram[hit];
                }
            }
        }
    }
    for (const auto& [dist,row] : result) {
        for (int d : dist) std::cout << d << ' ';
        std::cout << row.maximum;
        for (auto n : row.histogram) std::cout << ' ' << n;
        std::cout << '\n';
    }
}

