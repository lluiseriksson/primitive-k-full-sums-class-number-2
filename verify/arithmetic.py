"""Positive definite forms, local orders and grouped Euler expansion."""
from math import gcd, isqrt
from collections import Counter
from bounds import check, FIELDS


def norm(d,x):
    a,b = x
    return a*a + (d%2)*a*b + ((d+1)//4)*b*b


def product(d,x,y):
    a,b = x
    c,e = y
    return a*c-((d+1)//4)*b*e,a*e+b*c+(d%2)*b*e


def minor(d,x,y):
    a,b = x
    c,e = y
    return gcd(norm(d,x),norm(d,y),a*e-b*c,a*(c+(d%2)*e)+((d+1)//4)*b*e)


def split(d,p):
    if p==2:
        return int(d==15)-int(d==35)
    r = pow(-d,p//2,p)
    return -1 if r==p-1 else r


def forms(d):
    # Reduced positive primitive forms, with the usual boundary convention.
    return [(a,b,(b*b+d)//(4*a)) for a in range(1,isqrt(d//3)+1)
            for b in range(-a,a+1) if (b*b+d)%(4*a)==0
            and a<=(c:=(b*b+d)//(4*a)) and gcd(a,b,c)==1
            and (b>=0 or -b<a<c)]


def representations(d,n):
    for y in range(isqrt(4*n//d)+1):
        a = isqrt(4*n-d*y*y)
        if a*a==4*n-d*y*y and (a-d*y)%2==0:
            for z in sorted({a,-a}):
                x = (z-(d%2)*y)//2
                if y or x>0:
                    yield x,y


def minkowski(d):
    check(d in FIELDS and 4*d*10000<46*46*314*314//100,'Minkowski bound')
    check(len(forms(d))==2 and not list(representations(d,2)),'two classes')
    check(list(representations(d,1))==[(1,0)],'units')
    q = 3 if d==35 else 2
    r = int(d in (20,52))
    delta = (0,1) if d in (15,35) else (2,0)
    pairs = []
    for p in (2,3):
        for s in range(p):
            if (s*s-d%2*s+(d+1)//4)%p:
                continue
            generators = [product(d,x,y) for x in [(q,0),(-r,1)] for y in [(p,0),(-s,1)]]
            def spans(g):
                return all(minor(d,g,x)==q*p for x in generators)
            witnesses = [g for g in representations(d,q*p) if spans(g)]
            check(len(witnesses)==1,'principal pair')
            if p==q and s==r:
                check(witnesses==[delta],'Q square')
            pairs.append((p,s,witnesses[0]))
    return pairs


def primes(limit):
    flag = bytearray([1])*(limit+1)
    for p in range(2,limit+1):
        if flag[p]:
            yield p
            if p*p<=limit:
                flag[p*p::p] = bytes((limit-p*p)//p+1)


def iroot(x,e):
    a,b = 0,1<<((x.bit_length()+e-1)//e)
    while a+1<b:
        u = (a+b)//2
        if u**e<=x:
            a = u
        else:
            b = u
    return a


def character(d,p):
    # Local genus sign of a degree-one prime, including the exceptional odd prime.
    l = {15:5,20:5,24:3,35:5,40:5,52:13}[d]
    if p==l:
        return int(not list(representations(d,l)))
    return int(pow(p,l//2,l)!=1)


def euler(d,b):
    cap = 1<<(2*b)
    limit = iroot(cap,5)
    factors = []
    count = 0
    for p in primes(limit):
        v = split(d,p)
        q = p*p if v<0 else p
        if q<=limit:
            count += 1+int(v>0)
            factors.append((q**5,q,v==1,character(d,p) if v>=0 else 0))
    factors.sort()
    hist = Counter()
    total = 0
    def visit(i,n,bit,mult):
        nonlocal total
        total += mult
        if not bit:
            hist[n] += mult
        for j in range(i,len(factors)):
            y,q,two,odd = factors[j]
            n1 = n*y
            if n1>cap:
                break
            power,sign = 5,bit
            while n1<=cap:
                sign ^= odd
                choices = 2+max(0,power-9) if two else 1
                visit(j+1,n1,sign,mult*choices)
                power += 1
                n1 *= q
    visit(0,1,0,1)
    return count,total,hist


def orders(d,x):
    # The smaller split valuation is the exponent in the content.
    n = norm(d,x)
    check(n>0,'nonzero')
    g = gcd(*x)
    p = 2
    exps = []
    while n>1:
        if p*p>n:
            p = n
        if n%p==0:
            e,m = 0,0
            while n%p==0:
                e += 1
                n //= p
            while g%p==0:
                m += 1
                g //= p
            v = split(d,p)
            if v<0:
                check(e==2*m,'inert')
                exps.append(m)
            elif v==0:
                check(e//2==m,'ramification')
                exps.append(e)
            else:
                exps.extend(a for a in [m,e-m] if a)
        p += 1
    return sorted(exps)


def small_join(d,b):
    # Enumerate signed points directly, without using ideal generators.
    limit = 1<<b
    pts = {(x,y) for x in range(-2*limit,2*limit+1) for y in range(-limit,limit+1)
           if 0<norm(d,(x,y))<=limit**2 and all(j>=5 for j in orders(d,(x,y)))}
    hits = {(x,y,(-x[0]-y[0],-x[1]-y[1])) for x in pts for y in pts
            if (-x[0]-y[0],-x[1]-y[1]) in pts and minor(d,x,y)==1}
    return pts,hits
