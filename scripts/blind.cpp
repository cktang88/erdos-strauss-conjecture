// Search [lo,hi) for simultaneous misses of joined and both remainder rules.
// g++ -O3 -std=c++17 scripts/blind.cpp -o /tmp/blind
#include <algorithm>
#include <set>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
using List = std::vector<U>;
static List primes;


static void init_primes(U maxarg) {
    std::vector<bool> composite(std::sqrt(maxarg) + 3);
    for (U i=2; i<composite.size(); ++i) if (!composite[i]) {
        primes.push_back(i);
        for (U j=i*i; j<composite.size(); j+=i) composite[j]=true;
    }
}

// Only factor arguments up to 6*hi+6. For squared lists require n <= 4e9,
// so every generated divisor fits in uint64_t. Larger products use Wide.
static List divisors(U n, bool square=false, bool odd=false) {
    assert(n && (!square || n<=4000000000ULL));
    if (odd) while (n%2==0) n/=2;
    List ds{1};
    auto extend = [&](U q, int a) {
        if (square) a*=2;
        const U len=ds.size()*a;
        for (U j=0; j<len; ++j) ds.push_back(ds[j]*q);
    };
    for (U q : primes) {
        if (q*q>n) break;
        if (n%q) continue;
        int a=0;
        do {n/=q; ++a;} while (n%q==0);
        extend(q,a);
    }
    if (n>1) extend(n,1);
    return ds;
}

static bool fixed(U M, U j) {
    const U x=M+j, q=4*j-1;
    if (x>4000000000ULL) {
        auto D=divisors(x);
        for(U a:D) for(U b:D) {
            U r=(Wide(a)*b)%q;
            if((x+r)%q==0 || (4*r+1)%q==0) return true;
        }
        return false;
    }
    for (U d : divisors(x,true)) {
        U r=d%q;
        if ((x+r)%q==0 || (4*r+1)%q==0) return true;
    }
    return false;
}

static bool linear(U p,U j,U b,U m) {
    List dj=divisors(j,false,true), db=divisors(b,false,true);
    for (U e : dj) for (U t : db) {
        Wide s=Wide(e)*t;
        if ((s+1)%m==0 || (s+p)%m==0) return true;
    }
    return false;
}

static bool small(U p) {
    for (U m : {1,2,3,6}) for (U u : divisors(m)) {
        U a=m/u;
        for (U s:divisors(a*p+u,false,true))
            if ((s+1)%(4*m)==0) return true;
    }
    return false;
}

static bool joined(U p) {
    const U M=p/4;
    List ds=divisors(M);
    std::sort(ds.begin(),ds.end());
    for (U j : ds) {
        // For j | M, the dual and p+4j-1 tests imply fixed at j.
        // Offsets 3,7,11,15 have already been screened.
        if (j>4 && fixed(M,j)) return true;
        if (linear(p,j,p-M/j,4*(4*j-1))) return true;
    }
    return false;
}

static bool remainder(U p,U j,bool upper) {
    const U M=p/4;
    U k=M/j, r=M%j;
    if (r==0) return false;
    U A=4*j-1, V=4*r+1;
    if (upper) {
        ++k;
        A=4*j+1;
        V=4*(j-r)-1;
    }
    U g=std::gcd(A,V), a=A/g, u=V/g;
    U b=upper ? a*k-u : a*k+u;
    assert(b>0 && a*p+u==4*j*b);
    return linear(p,j,b,4*u*a);
}

struct Counts {
    U residual=0, missed=0, lost=0, deepest=0, example=0;
};

static void probe(U p,Counts& c,bool strong) {
    const U M=p/4;
    if (strong && small(p)) return;
    if (fixed(M,3) || fixed(M,4)) return;
    ++c.residual;
    if (joined(p)) return;
    ++c.missed;
    for (U j=2; j*j<=M; ++j) {
        if (remainder(p,j,false) || remainder(p,j,true)) {
            if (j>c.deepest) {
                c.deepest=j; c.example=p;
                std::cout<<"record p="<<p<<" j="<<j<<std::endl;
            }
            return;
        }
    }
    ++c.lost;
    std::cout<<"MISS p="<<p<<" M="<<M<<std::endl;
}

// Segmented sieve in the index n of p=840n+rho. At offsets 3 and 7
// remove exactly the forbidden prime factors of x=M+1 or M+2. The
// second such factor, if necessary, must be <= sqrt(x): x is already
// a nonzero square modulo the respective offset.
struct Strike { U modulus, residue; };
static void scan(U lo,U hi,U rho,Counts& count,bool strong) {
    U first=lo>rho ? (lo-rho+839)/840 : 0;
    U stop=hi>rho ? (hi-rho+839)/840 : 0;
    std::vector<Strike> strikes;
    for (U q : primes) if (q>7 && q*q<hi) {
        U a=1;
        while ((1+a*q)%840) ++a;
        const U inv=(1+a*q)/840;
        auto cross_off=[&](U delta,bool primality,U mult=1) {
            U z=mult*rho+delta;
            while (z%mult) z+=q;
            U n=(q-((z/mult)*inv)%q)%q;
            if (primality && 840*n+rho==q) n+=q;
            if (n<first) n+=((first-n+q-1)/q)*q;
            strikes.push_back({q,n});
        };
        cross_off(0,true);
        if (q%3==2) cross_off(3,false);
        if (q%7==3 || q%7==5 || q%7==6) cross_off(7,false);
        if (strong) {
            // A forbidden prime factor itself or its complementary divisor
            // supplies -1 modulo 4*m. See research/Blind.md.
            if (q%4==3) cross_off(1,false);
            if (q%8>=5) {cross_off(2,false);cross_off(1,false,2);}
            if (q%12==11) cross_off(1,false,3);
            if (q%24==17||q%24==23) {cross_off(6,false);cross_off(1,false,6);}
            if (q%24==19||q%24==23) {cross_off(3,false,2);cross_off(2,false,3);}
            if (q%15==14) cross_off(15,false);
        }
    }
    constexpr U block=1<<20;
    std::vector<unsigned char> alive(block);
    for (U a=first; a<stop; a+=block) {
        U b=std::min(stop,a+block);
        std::fill(alive.begin(),alive.end(),1);
        for (auto& s : strikes)
            for (; s.residue<b; s.residue+=s.modulus) alive[s.residue-a]=0;
        for (U n=a; n<b; ++n) if (alive[n-a] && n*840+rho>1) probe(n*840+rho,count,strong);
    }
    std::cout<<"through rho="<<rho<<" selected="<<count.residual
        <<" joined_misses="<<count.missed<<" combined_misses="<<count.lost<<std::endl;
}

// At one prime use all four joined tests and deduplicate odd divisors
// per index. Recover the split from F directly instead of using b.
static bool verify(U p) {
    if (p<=7 || p%24!=1 || p>8000000000ULL) return false;
    init_primes(6*p+6);
    for (U q:primes) if (q*q<=p && p%q==0) return false;
    U M=p/4;
    for (U j=1;j<=4;++j) if (fixed(M,j)) return false;
    List dj=divisors(M);
    for (U j:dj) {
        U q=4*j-1;
        if (fixed(M,j)) return false;
        for (U r:divisors(j,true)) if ((p+4*r)%q==0) return false;
        if (linear(p,1,p+q,4*q) || linear(p,j,p-M/j,4*q)) return false;
    }
    std::cout<<"p="<<p<<" M="<<M<<" exact_indices="<<dj.size()<<"\n";
    std::set<std::pair<U,U>> both;
    for (bool upper:{false,true}) {
        std::set<std::pair<U,U>> side;
        U count=0, tests=0;
        for (U j=1;j*j<=M;++j) {
            U r=M%j;
            if (!r) continue;
            ++count;
            U u=upper ? 4*(j-r)-1 : 4*r+1;
            U a=upper ? 4*j+1 : 4*j-1;
            U g=std::gcd(u,a);
            u/=g;
            a/=g;
            side.emplace(u,a);
            both.emplace(u,a);
            U f=a*p+u;
            assert(f%(4*j)==0);
            while (f%2==0) f/=2;
            U d=std::gcd(j,f);
            List left=divisors(d), right=divisors(f/d);
            std::set<U> odd;
            for (U e:left) for (U t:right) odd.insert(e*t);
            tests+=odd.size();
            for (U s:odd) if ((s+1)%(4*u*a)==0 || (s+p)%(4*u*a)==0) return false;
        }
        std::cout<<(upper?"upper":"lower")<<" indices="<<count<<" pairs="<<side.size()
                 <<" odd_divisors="<<tests<<"\n";
    }
    std::cout<<"MISS distinct_pairs="<<both.size()<<"\n";
    for (U s:divisors(p+2)) if ((s+1)%8==0) {
        std::cout<<"outside menu u=2 a=1 s="<<s<<"\n";
        break;
    }
    return true;
}

int main(int argc,char** argv) {
    if (argc==3 && std::string(argv[1])=="--verify") {
        if (verify(std::stoull(argv[2]))) return 0;
        std::cerr<<"Not a verified miss (verify expects a prime <= 8000000000).\n";
        return 1;
    }
    if (argc<3 || argc>4 || (argc==4 && std::string(argv[3])!="strong")) {
        std::cerr<<"Usage: blind lo hi [strong] or blind --verify p\n";
        return 2;
    }
    bool strong=argc==4;
    U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);
    if (lo>=hi || hi>1000000000000ULL) return 2;
    init_primes(6*hi+6);
    Counts c;
    for (U rho:{289,529,121,169,361,1})
        if (!strong || rho==289 || rho==529) scan(lo,hi,rho,c,strong);
    std::cout<<"deepest joint remainder index="<<c.deepest<<" p="<<c.example<<std::endl;
}
