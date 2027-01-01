"""Exact replay of the projected-ratio cycle proof in programs/C.md. Requires SymPy."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, prod
from sympy import divisors, isprime, n_order, primerange


def mod(v, q):
    return v.numerator*pow(v.denominator, -1, q) % q


def values(n, q, project=False):
    out = {}
    for c in divisors(n*n):
        v = Fraction(n, int(c))
        a = mod(v, q)
        out.setdefault(min(a, q-a) if project else a, v)
    return out


def triple(p, q, ratio):
    x = (p+q)//4
    c = x/ratio
    assert c.denominator == 1
    c = c.numerator
    assert x*x % c == 0
    e = x*x//c
    if mod(ratio, q) == q-1:
        assert (x+c) % q == 0 and (x+e) % q == 0
        y, z = p*((x+c)//q), p*((x+e)//q)
        assert y % p == z % p == 0
    else:
        assert mod(ratio, q) == -p % q
        assert (p*x+p*p*c) % q == 0 and (p*x+e) % q == 0
        y, z = (p*x+p*p*c)//q, (p*x+e)//q
        assert y % p == 0 and gcd(z, p) == 1
    assert 4*x*y*z == p*(x*y+x*z+y*z) and gcd(p, x) == 1
    return c, (x, y, z)


def cycles(p, q, a, b, c):
    """Enumerate 4-edge walks first, then 2-edge walks. No lift signs in the search."""
    x = (p+q)//4
    assert 4*x == p+q and x % (a*b*c) == 0 and gcd(p,q) == 1
    left, right = values(a,q,True), values(b,q,True)
    edges = {}
    for v in values(c,q).values():
        for t in [-1, -p]:
            for j in right:
                k = t*j*pow(mod(v,q),-1,q) % q
                i = min(k, q-k)
                if i in left:
                    edges.setdefault((i,j), []).append((i,j,v,t))
    def negative(walk):
        return mod(prod((v/t)**((-1)**r) for r,(_,_,v,t) in enumerate(walk)), q) == q-1
    def check(walk):
        witnesses = []
        for i,j,v,t in walk:
            ratio = left[i]*v/right[j]
            z = mod(ratio/t,q)
            assert z in [1,q-1]
            if z == 1:
                witnesses.append(triple(p,q,ratio))
        assert len(witnesses)%2 == 1
        return walk, witnesses
    for i,j in combinations(left,2):
        for u,v in combinations((b for b in right if (i,b) in edges and (j,b) in edges),2):
            for w in product(edges[i,u],edges[j,u],edges[j,v],edges[i,v]):
                if negative(w):
                    yield check(w)
    for e in edges.values():
        for w in combinations(e,2):
            if negative(w):
                yield check(w)


def certified_prime():
    v = 4276212713682341549535892183
    u = 8023330056058185858559321566476134229463566710777
    p = 15163441284713818390653157354430332254912656139932937843940047236352121
    certified = set()
    for n,a,fs in [
        (v,3,[2,3,107,151,199,243343,510089,1785786077]),
        (u,7,[2]*3+[3]*4+[59,109,1649324993,272983,v]),
        (p,19,[2]*3+[3,5,7,28493,179671,439488653,u]),
    ]:
        assert prod(fs) == n-1 and pow(a,n-1,n) == 1
        for f in set(fs):
            assert f in certified or (f>1 and all(f%r for r in range(2,isqrt(f)+1)))
            assert gcd(n,pow(a,(n-1)//f,n)-1) == 1
        certified.add(n)
    return p


def example():
    p = certified_prime()
    q, g, d, cofactor = 36451, 34112, 729, 1733763659
    pairs = [(2339,731359), (69061,433571), (465809,538711),
             (7901,80803), (117991,482501), (27073,172877)]
    primes = [l for pair in pairs for l in pair]
    U = prod(primes)
    x = U*cofactor
    assert 4*x == p+q and p%840 == 1 and gcd(x,840)==1
    assert all(isprime(l) for l in primes+[q,cofactor])
    assert len(set(primes+[cofactor])) == 13
    assert q%8==3 and g == -p%q and n_order(g,q) == d
    assert pow(4,2*d,q) != 1
    i = (q+1)//4
    assert 3*i*i <= p//4 and all((4*r-g)%q for r in divisors(i*i))
    for j,pair in enumerate(pairs):
        for l in pair:
            assert l%q == (-pow(g,3**j,q))%q
            assert n_order(l*l%q,q) == d//3**j
    def lifts(primes):
        keys = {min(a,q-a):j for j in range(d) for a in [pow(g,j,q)]}
        out = {}
        for exps in product((-1,0,1),repeat=len(primes)):
            value = prod(Fraction(l)**e for l,e in zip(primes,exps))
            a = mod(value,q)
            key = keys[min(a,q-a)]
            assert key not in out
            out[key] = value
        assert len(out) == d
        return out
    A, B = map(lifts, zip(*pairs))
    direct = [A[j]/B[j] for j in range(d) if mod(A[j]/B[j],q) == q-1]
    reflected = [A[(j+1)%d]/B[j] for j in range(d)
                 if mod(A[(j+1)%d]/B[j],q) == g]
    assert not direct and reflected == [Fraction(1,U)]
    c, xyz = triple(p,q,reflected[0])
    assert c == x*U
    # Count all 3**13 choices independently by integer residue convolution.
    counts = {1:1}
    for l in primes+[cofactor]:
        new = {}
        for a,count in counts.items():
            for b in (1,l,l*l):
                key = a*b%q
                new[key] = new.get(key,0)+count
        counts = new
    assert sum(counts.values()) == 3**13
    assert not counts.get(-x%q,0) and counts[-pow(4,-1,q)%q] == 1
    print(f"Certified prime {p} ({len(str(p))} digits) q={q} d={d}.")
    print("Unique Type I divisor",c,"denominators",xyz)


def hard_controls():
    # The given budgets are tested for a negative cycle before using lift signs.
    for p,q,a,b,c in [
        (8803369,199,2,967,1138),
        (1001547692209,371,467,605831,885),
        (100001296903369,327,2,2688289,4649858),
        (1044241,71,53,821,6),
        (6207601,19,5,1471,211),
        (944329,183,2,376,314),
    ]:
        i = (q+1)//4
        x = (p+q)//4
        assert 3*i*i<=p//4
        if p == 8803369:
            assert (-p) % q == 192 and n_order(-p,q) == 198 and pow(-p,99,q) == q-1
        walk, hits = next(cycles(p,q,a,b,c))
        assert len(walk)==4 and len(hits)%2==1
        assert q-1 not in values(x,q)
        dual = any((4*r+p)%q==0 for r in divisors(i*i))
        assert not dual
        print("input",p,"q",q,"dual hit",dual,"walk",walk,
              "Type I divisors",[w[0] for w in hits])


def controls():
    # The square is a coprime control. For numerator 4j the denominators
    # of a 4/p solution would all need to be divisible by j.
    for p,j in [(2521**2,1),(241,2),(1129,3),(2521,3),
                (12241,3),(83449,4),(2763601,5)]:
        tested=hits=0
        for q in range(3,min(4*isqrt(p//12),501),4):
            if gcd(p,q)!=1:
                continue
            tested+=1
            x=(p+q)//4
            ratios=values(x,q)
            # Count all divisors individually, including repeated residues.
            for c in divisors(x*x):
                if (c+x)%q and (4*c+1)%q:
                    continue
                hits+=1
                assert j>1
                e=x*x//c
                if not (c+x)%q:
                    y,z=p*((x+c)//q),p*((x+e)//q)
                    assert any(n%j for n in (x,y,z))
                if not (4*c+1)%q:
                    y,z=(p*x+p*p*c)//q,(p*x+e)//q
                    assert any(n%j for n in (x,y,z))
            if q-1 in ratios or -p%q in ratios:
                assert j>1
        print("control",p,"j",j,"rows",tested,"unrestricted hitting divisors",hits)


if __name__ == '__main__':
    example()
    hard_controls()
    controls()
