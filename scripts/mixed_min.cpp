// Exhaustive auxiliary-length comparison for two fixed inputs.
// From the repository root, compile with g++ -O3 -std=c++17 scripts/mixed_min.cpp -o /tmp/mixed_min
#ifdef NDEBUG
#error Run with assertions enabled
#endif
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
struct Choice {
    U s,a,b,d,A;
};
struct Results {
    U minimum=100, rows=0, factorizations=0;
    std::vector<Choice> hits;
    void test(U s, U a, U d, U A) {
        for(U L=1; L<=minimum; ++L) {
            if(Wide(L)*s < d) continue;
            Wide target = Wide(L)*s-d;
            U lo=0,hi=1ULL<<32;
            assert(target<Wide(hi)*hi);
            while(lo+1<hi) {
                U mid=(lo+hi)/2;
                if(mid*mid<=target)lo=mid; else hi=mid;
            }
            if(lo*lo==target) {
                if(L<minimum) {
                    minimum=L;
                    hits.clear();
                }
                hits.push_back({s,a,lo,d,A});
                break;
            }
        }
    }
};

static Results scan(U p) {
    assert(p<=124138249 && p%840==529);
    for(U q=2;q*q<=p;++q)assert(p%q);
    U end=2*p/3;
    // 0 denotes a prime and each stored divisor is <= sqrt(end).
    std::vector<std::uint16_t> least(end+1);
    for(U q=2;q*q<=end;++q)
        if(!least[q])for(U j=q*q;j<=end;j+=q)if(!least[j])least[j]=q;
    Results out;
    std::vector<U> divisors;
    for(U x=p/4+1; x<=end; ++x) {
        divisors.assign(1,1);
        U rem=x;
        while(rem>1) {
            U q=least[rem] ? least[rem] : rem;
            U count=divisors.size(), power=1;
            do {
                rem/=q;
                for(int j=0;j<2;++j){
                    power*=q;
                    for(U k=0;k<count;++k)divisors.push_back(power*divisors[k]);
                }
            } while(rem%q==0);
        }
        U s=4*x-p;
        for(U n:divisors) {
            if((4*n+1)%s)continue;
            U g=std::gcd(n,x), a=n/g, A=x/g, d=g/a;
            assert(a*a*d==n && A*a*d==x && (A+p*a)%s==0);
            U v=(A+p*a)/s;
            if(v<a)continue;
            ++out.rows;
            U rev=4*A*v*d-p;
            assert(Wide(rev)*((4*n+1)/s)==Wide(4)*v*v*d+1);
            for(U j=1;j*j<=d;++j)if(d%(j*j)==0){
                ++out.factorizations;
                out.test(s,a*j,d/(j*j),A*j);
                if(a!=v)out.test(rev,v*j,d/(j*j),A*j);
            }
        }
    }
    assert(!out.hits.empty());
    std::cout<<p<<" normalized "<<out.rows<<" decompositions "<<out.factorizations
             <<" minimum "<<out.minimum<<" minimizers "<<out.hits.size()<<std::endl;
    for(auto w:out.hits)std::cout<<w.s<<" "<<w.a<<" "<<w.b<<" "<<w.d<<" "<<w.A<<"\n";
    return out;
}
int main(){
    auto a=scan(2457529);
    assert(a.rows==187 && a.factorizations==241 && a.minimum==4 && a.hits.size()==19);
    auto b=scan(124138249);
    assert(b.rows==190 && b.factorizations==258 && b.minimum==6 && b.hits.size()==3);
    const U p=124138249, x=(p+23)/4, D=1552, R=177715561;
    assert(x*x%(D*R)==0 && (2*D+1)%23==0 && (2*R)%23==1);
    assert(x%D && x%R);
    const U y=(p+19)/4;
    assert(y*y%2047==0 && (y+2047)%19==0);
}
