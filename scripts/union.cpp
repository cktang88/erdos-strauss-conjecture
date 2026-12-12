// Test the least nonresidue, then every negative prime in the specified forms.
// g++ -O3 -std=c++17 scripts/union.cpp -o /tmp/union
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
static std::vector<unsigned> least, primes;

U power(U x, U a, U p) {
    U r = 1;
    for (x %= p; a; a >>= 1, x = x*x%p)
        if (a&1) r = r*x%p;
    return r;
}

// r runs through divisors of m^2. Reduce p to 4x modulo t.
// Each of the three tests corresponds to D = r, pr, p^2 r respectively.
U first(U p, U q) {
    std::vector<U> ds;
    for (U m=p/(4*q)+1; m<=p/(2*q); ++m) {
        U x=q*m, t=4*x-p;
        auto hit = [=](U r) {
            U a=r%t;
            return (a+4*x*x)%t==0 || (a+x)%t==0 || (4*a+1)%t==0;
        };
        if (hit(1)) return x;
        ds.resize(1);
        ds[0]=1;
        for (U n=m; n>1;) {
            U f=least[n], b=1, count=ds.size();
            while (n%f==0) {
                n/=f;
                for (int j=0; j<2; ++j) {
                    b*=f;
                    for (U k=0; k<count; ++k) {
                        U r=b*ds[k];
                        if (hit(r)) return x;
                        ds.push_back(r);
                    }
                }
            }
        }
    }
    return 0;
}

U nonresidue(U p, U after) {
    // The six classes force 2, 3, 5, 7 to be residues. Use reciprocity.
    for (U q : primes)
        if (q>after && power(p,q/2,q)==q-1) return q;
    throw std::runtime_error("nonresidue list exhausted");
}

int main(int argc, char **argv) {
    const U B=argc>1 ? std::stoull(argv[1]) : 10000000;
    if (B<10000 || B>2200000000ULL) return 2;
    least.resize(B/22+1);
    for (U i=2; i<least.size(); ++i) if (!least[i]) {
        primes.push_back(i);
        for (U n=i; n<least.size(); n+=i) if (!least[n]) least[n]=i;
    }
    std::vector<bool> composite(B);
    for (U q : primes) {
        if (q*q>=B) break;
        for (U n=q*q; n<B; n+=q) composite[n]=true;
    }
    U count=0, failed=0, missed=0;
    for (U base=0; base<B; base+=840) for (U a : {1,121,169,289,361,529}) {
        U p=base+a;
        if (p<2 || p>=B || composite[p]) continue;
        ++count;
        U d=nonresidue(p,7);
        if (first(p,d)) continue;
        ++failed;
        U L=nonresidue(p,d);
        if (L>1000) throw std::runtime_error("form size limit");
        std::set<U> Q;
        auto add = [&](U q) { if (power(q,p/2,p)==p-1) Q.insert(q); };
        for (U i=1; 2*i<L; ++i) {
            U n=p+4*d*i*i;
            for (U f=2; f*f<=n; ++f) if (n%f==0) {
                add(f);
                while (n%f==0) n/=f;
            }
            if (n>1) add(n);
        }
        U qhit=0, x=0;
        for (U q : Q) if ((x=first(p,q))) { qhit=q; break; }
        if (!x) ++missed;
        std::cout << p << ' ' << d << ' ' << L << ' ' << qhit << ' ' << x << std::endl;
    }
    std::cout << "primes=" << count << " first_misses=" << failed
              << " total_misses=" << missed << '\n';
}
