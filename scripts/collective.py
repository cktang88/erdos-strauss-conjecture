"""Exact arithmetic controls for the moving Type I norm test."""
from math import gcd, prod
from sympy import divisors as all_divisors, factorint, jacobi_symbol, primerange, isprime, primitive_root

hard = (8803369, 1001547692209, 100001296903369)
composites = (1044241, 6207601, 2521**2)
controls = ((241, 2), (1129, 3), (2521, 3), (12241, 3), (83449, 4), (2763601, 5))

def test(p,q):
    assert p%4 == 1 and q%4 == 3 and isprime(q) and jacobi_symbol(p,q) == -1
    N = p*p+4*q
    n = q-1
    generator = next(x for x in range(primitive_root(q)**2%q,4*q,q) if x%4 == 3)
    log = {pow(generator,j,4*q): j for j in range(n)}
    assert len(log)==n and (-p)%(4*q) in log
    factors = [int(f) for f,k in factorint(N).items() for _ in range(k)]
    labels = [log[f%(4*q)] for f in factors]
    def weight(j):
        d = min(j%n,(-j)%n)
        return n*n - 4*d*d
    R = sum(prod(weight(h*j) for j in labels) for h in range(1,n))
    D = (n*n)**len(labels)
    # Enumerate all subset labels independently to check the estimate.
    divisors = [1]
    for f in factors:
        divisors += [f*d for d in divisors]
    counts = [0]*n
    for d in divisors:
        counts[log[d%(4*q)]] += 1
    assert all(abs(n*c-len(divisors))*D <= len(divisors)*R for c in counts)
    targets = sorted(set(d for d in divisors if (p+d)%(4*q)==0))
    if R<D:
        assert targets and min(counts)>0
    for s in targets:
        a = (p+s)//(4*q)
        v = (p+N//s)//(4*q)
        x,y,z = q*a,q*v,p*q*a*v
        assert p*(x*y+x*z+y*z)==4*x*y*z
        assert gcd(x,y,z)==q
        if isprime(p):
            assert x%p and y%p and z%p==0
    return R,D,targets

def check_example():
    p,q,s = 1915201,11,163
    assert isprime(p) and next(a for a in range(1,q+1) if pow(a,(p-1)//2,p)==p-1)==q
    x,i = (p+q)//4,(q+1)//4
    assert x==478803 and i==3
    # Direct and reflected completions at x, then the other QuickII test.
    assert all((x+d)%q and (4*d+1)%q for d in all_divisors(x*x))
    assert all((p+4*d)%q for d in all_divisors(i*i))
    def quick(j):
        t,b = 4*j-1,p//4+j
        return (any((b+d)%t==0 for d in all_divisors(b*b)) or
                any((p+4*d)%t==0 for d in all_divisors(j*j)))
    assert next(j for j in range(1,13) if quick(j))==12
    R,D,targets = test(p,q)
    assert R<D and s in targets
    w = (p*p+4*q)//s
    a,v = (p+s)//(4*q),(p+w)//(4*q)
    triple = q*a,q*v,p*q*a*v
    assert triple==(478841,5626237804,469062904342271490724)
    print(p,q,"first nonresidue, both row tests miss, norm hit",s,triple,"bound",R,"/",D)

def main():
    check_example()
    for p,j in [(p,1) for p in hard+composites]+list(controls):
        hits,guarantees=[],[]
        for q in primerange(3,200):
            if q%4==3 and jacobi_symbol(p,q)==-1:
                R,D,targets = test(p,q)
                if targets:
                    hits.append(q)
                    assert j==1 or q%j
                if R<D:
                    guarantees.append((q,targets[0]))
        print(p, 'hits', hits,'guaranteed', guarantees,flush=True)

if __name__=='__main__':
    main()
