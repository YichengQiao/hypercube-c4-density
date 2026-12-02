#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
using Word = std::uint64_t;
int main() {
    std::vector<Word> lower{0,1};
    for (unsigned d=0; d<5; ++d) {
        std::vector<Word> next;
        for (Word a : lower) for (Word b : lower) {
            if (!(b & ~a)) next.push_back(a | (b<<(1u<<d)));
        }
        lower.swap(next);
    }
    std::array<Word,6> axis{};
    for (int x=0;x<64;++x) for (int i=0;i<6;++i)
        if (x&(1<<i)) axis[i]|=Word(1)<<x;
    std::array<int,41> mx{};
    std::array<int,41> qty{};
    std::array<Word,41> examples{};
    for (Word a : lower) for (Word b : lower) {
        if (b&~a) continue;
        Word w=a|(b<<32);
        int n=std::popcount(w);
        if (n>40) continue;
        bool good=true;
        for (Word mask:axis) if (std::popcount(mask&w)<4) { good=false;break; }
        if (!good) continue;
        int score=0;
        for (int i=0;i<6;++i) for (int j=0;j<i;++j)
            score+=std::popcount(axis[i]&axis[j]&w);
        ++qty[n];
        if (score>mx[n]) { mx[n]=score;examples[n]=w; }
    }
    for (int n=0;n<=40;++n) std::printf("%d %d %d %016llx\n",n,qty[n],mx[n],
                                            static_cast<unsigned long long>(examples[n]));
}

