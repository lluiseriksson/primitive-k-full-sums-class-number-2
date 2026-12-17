"""Directed rational endpoints for the two spectral comparisons."""
from fractions import Fraction as F
from functools import cache

S = 10**8
R = F(23,18)
T = F(11535,100000)
FIELDS = (15,20,24,40,52,35)
ODD = {15:(5,),20:(5,),24:(),35:(5,7),40:(5,),52:(13,)}
DEBT = (3030790,2517312,2153207,1881325)
PROFILE = [(F(1),F(4,3),1),(F(4,3),F(4),2),(F(4),F(9,2),1)]
# Contact and derivative depths, type, weight in thousandths, lower endpoint.
TESTS = [(1,1,0,436,31262342),(1,1,1,331,14878602),
         (3,2,0,1233,82082528),(3,2,1,1000,35414709),
         (5,4,0,2135,149420226),(5,4,1,1622,69156625),
         (6,5,0,2578,181849129),(6,5,1,1959,84921635),
         (7,6,0,3020,213938527),(7,6,1,2294,100428661),
         (8,7,0,3460,245818291),(8,7,1,2628,115776409),
         (F(7,2),F(5,2),0,1462,99465213),
         (F(9,2),F(7,2),1,1453,61121364),(2,1,1,750,12001123),
         (2,1,0,750,44200000),(F(5,2),1,0,1000,45500000),
         (F(5,2),1,1,500,19000000)]


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


@cache
def series(x):
    y = F(x-1,x+1)
    lo = 2*sum(F(y**j,j) for j in range(1,50,2))
    return lo,lo+F(2*y**51,51*(1-y*y))


@cache
def logq(x):
    x = F(x)
    check(x>0, 'log domain')
    if x<1:
        a,b = logq(F(1,x))
        return -b,-a
    n = 0
    while x>2:
        n += 1
        x = F(x,2)
    return tuple(a+n*b for a,b in zip(series(x),series(F(2)),strict=True))


@cache
def upper(x):
    l,h = logq(x)
    check(int(l*S)==int(h*S) and x>1,'log grid')
    return F(int(h*S)+1,S)


def constant_check():
    def atan(p,n):
        return sum(F((-1)**j,(2*j+1)*p**(2*j+1)) for j in range(n))
    pi = 16*atan(5,8)-4*atan(239,5)
    gamma = sum(F(1,j) for j in range(1,101))-logq(100)[1]-F(1,200)
    check(gamma+logq(2*pi)[0]>F('2.41508'),'Gamma')
    a = [(F(1,h),F(1,l),w) for l,h,w in PROFILE]
    check(sum((h-l)*w for l,h,w in a)==R,'order mass')
    def term(x,c):
        check(x>=0,'kernel argument')
        return x*c*logq(x)[int(c>0)] if x else F(0)
    total = F(0)
    overlap = {2:0,3:0,4:0}
    for l,h,w in a:
        r = F(w*w,2)
        total += term(h,r)+term(l,-r)+term(h-l,-r)-r*(h-l)*F('2.41508')
        for s,t,v in a:
            r = F(w*v,4)
            if h<=s:
                total += term(t-l,-2*r)+term(s-l,2*r)+term(t-h,2*r)+term(s-h,-2*r)
            total += term(h+t,r)+term(h+s,-r)+term(l+t,-r)+term(l+s,r)
            for q in overlap:
                overlap[q] += w*v*max(0,min(h,F(t,q))-max(l,F(s,q)))
    check(overlap=={2:F(29,36),3:F(2,9),4:F(1,36)},'overlaps')
    total += sum(x*upper(min(q,6-q)) for q,x in overlap.items())
    check(total<2*R*F('-.33454'),'spectral fee')
    check(logq(F(27,2))[1]<2*F('1.302'),'mass bound')
    for n,h in [(12,30),(6,13)]:
        cost = (5 if n==12 else 1)*upper(2)
        check(F(h-cost,n)-F(upper(3),4)-F('.33454')>F('1.302'),'rational mark')


def arch():
    check(F("1.73205")**2<3<F("1.732051")**2,'radical')
    for x,y,z in [('3.732051','1.55114','2.50061'),('.26795','.64470','1.98681')]:
        check(F(y)**3>F(x) and F(z)**3>3*F(y)*F(z)+4,'cubic')
    check(2*42>=9*9 and 42*logq(2)[0]>13,'small summand threshold')


def fee():
    p = lambda a: int(S*logq(a)[0])
    inc = 160*p(5)+88*p(11)+38*p(19)+164*241508000
    dec = 100*(p(2)+1)+626*(p(3)+1)+34*(p(17)+1)
    return F((inc-dec)//368000,100000)


def infinity(k):
    if k==5:
        return F(int(logq(F(250061*198681,10**10))[0]*S)//4 + 1,S)
    return F(int(logq(2)[0]*S)//2+1,S)


def integral(c,d,j,milli,high=False):
    w = F(milli,1000)
    result = -w*(F(logq(2)[not high],2)+F(logq(3)[not high] if j else -logq(3)[high],4))
    for a,b,r in PROFILE:
        lines = [(F(w,2),0),(F(-w,2),c)] if r==1 else [(w,0),(F(0),d),(-w,2*c)]
        cuts = {a,b}
        for u,v in lines:
            for x,y in lines:
                if x!=u and a<F(y-v,u-x)<b:
                    cuts.add(F(y-v,u-x))
        cuts = sorted(cuts)
        for l,h in zip(cuts,cuts[1:]):
            u,v = min(lines,key=lambda p:F(p[0]*(h+l),2)+p[1])
            result += u*logq(F(h,l))[int((u<0)!=high)]+v*(F(1,l)-F(1,h))
    return F(result,R)


def margin_indices():
    out = []
    for c,d,j,w,n in TESTS[:14]+[TESTS[15],TESTS[14]]+TESTS[16:]:
        a,b = (10**16*(integral(c,d,j,w,flag)-F(n,S)) for flag in (False,True))
        check(0<int(a)<a<=b<int(a)+1,'strict calibration interval')
        out.append(int(a))
    return out


def rate(k):
    return T-F(DEBT[min(k,8)-5],k*S)


def losses(d,k):
    if d in (24,40):
        x,y = F(113,184),6*T
    elif d in (20,52):
        x,y = F(77,184),F(45,92)
    else:
        x = F(7,92)
        y = F(int(2000*(T+F(DEBT[0]-DEBT[1],S)))+1,1000)
    return (x if k==5 else y, F(7,23) if d%3==0 else F(5,46), F(9,46))


def local_check():
    for c,d,j,w,n in TESTS:
        check(integral(c,d,j,w)>F(n,S),('gain',c,j))
    a = [F(row[-1],S) for row in TESTS]
    def pair(i):
        return F(a[i]+a[i+1],4)
    check(pair(0)>T,'increment')
    for k in range(5,9):
        check(pair(2*k-6)>=k*rate(k),'calibration')
    def dy(l,contact=False):
        return F(F(l,2)-F(3,8)-F(int(contact),36),R)
    for l in map(F,('1','1.5','2','2.375','1.875','2.5')):
        check(F(l-1,8)+F(3*l-2,8)==R*dy(l),'dyadic words')
    for l,g in [(F(1,2),F(5,46)),(F(1),F(7,23))]:
        check(F(min(F(1,2),1-l),12)+F(1-3*l,36)-F(l,3)==-R*g,'ternary words')
    check(5*T+F(5,92)-F(1,8)-pair(12)<F(5,46),'X at three')
    check(F(5*T,2)+F(7,46)-F(1,8)-F(a[14],4)<F(7,23),'X ramified three')
    check(2*(5*T-F(1,8)-pair(12))<F(5,46) and 5*T-F(1,4)-F(a[14],2)<F(7,23),'Y at three')
    check(2*T-pair(14)+F(1,24*R)<F(9,46) and 6*T-2*pair(2)<F(9,46),'odd tame')
    check(5*T-F(1,4)-pair(2)<F(7,92) and dy(1,True)==F(7,92),'X unramified two')
    for r,L in [(24,F(2)),(20,F(3,2))]:
        u = losses(r,5)[0]
        check(dy(1+L-F(5,8),True)==u and F(5*T,2)+dy(L)-F(1,6)<u,'X low two')
        check(3*T-F(1,4)+F(dy(L),2)+F(L-1,4*R)<u,'X high two')
    check(max(2*(T+F(x-y,S)) for x,y in zip(DEBT,DEBT[1:]+DEBT[-1:]))<F('.241'),'Y unramified two')
    check(dy(F(5,2))<6*T==losses(24,6)[0],'Y ramified')
    check(dy(1)<F('.241'),'Y comparisons')


    check(6*T-2*pair(14)<dy(2) and 7*T-2*pair(16)<dy(2)==losses(20,6)[0],'light different')
    check(4*T-2*pair(14)<F(9,46) and 8*T-2*pair(2)<5*T,'thin A')
    for L,extra in [(1,0),(F(3,2),0),(2,F(9,46))]:
        m = 5 if L==1 else F(5,2)
        check(dy(1+L-F(m,6))<5*T+extra,'thin two')
    check(F(5,6)-2+F(1,2)==F(-2,3) and F(5,12)-2+F(1,2)==F(-13,12),'thin three')
    check(F(1,6)==F(5,30) and F(1,12)==F(5,60) and F(1,60*R)==F(3,230),'thin charge')


def base(d,k):
    l,m,p = losses(d,k)
    return infinity(k)-fee()+l*upper(2)+(m+F(1,4))*upper(3)+p*sum(upper(z) for z in ODD[d])


def thin(d):
    _,m,p = losses(d,5)
    l = 5*T+(F(9,46) if d in (24,40) else 0)
    if d==35:
        l = F(int((8*T-F(82082528+35414709,2*S))*1000)+1,1000)
        check(l==F(336,1000) and 37>=27,'supplementary loss')
    a = F(int(logq(F(513,512))[0]*S)//2+1,S)
    check(logq(F(513,512))[1]<2*a,'thin arch')
    total = a-fee()+l*upper(2)+(m+F(1,4))*upper(3)+p*sum(upper(z) for z in ODD[d])
    return F(total,2*(rate(5)-F(1,12))-F(3 if d==35 else 4,230))


def cap(d,k):
    r = 1 if k==5 else 2
    return F(base(d,k),r*(rate(k)-F(1,12)))


def limits(d,k):
    h = cap(d,k)
    u = int(10**5*h)+1
    b = 1+int(F(h,upper(2)))
    check(h<F(u,10**5)<b*(upper(2)-F(1,S)),'strict rounding')
    return u,b


def gap(d):
    return int(logq(3 if d==35 else 2)[0]*S)


def reciprocal(d):
    # Last possible order by the decreasing comparison, independent of the joins.
    n = 6
    while (n+1)*gap(d)<=2*S*cap(d,n+1):
        n += 1
    return n,int(max((j-1)*cap(d,j) for j in range(5,n+1)))+1


def verify():
    constant_check()
    arch()
    local_check()
    check(all(x>=y>0 for x,y in zip(DEBT,DEBT[1:])),'debt monotonicity')
    for d in FIELDS:
        check(cap(d,5)>30 and cap(d,5)>cap(d,6),'transition')
        check(base(d,6)>0 and base(d,6)>26*(T-F(1,12)),'tail')
        check(thin(d)<(37 if d==35 else 42)*logq(2)[0] and fee()==F('.33454'),'thin coverage')
        check(4*infinity(5)>logq(F(250061*198681,10**10))[1] and 2*infinity(6)>logq(2)[1],'arch')
        n,C = reciprocal(d)
        print(f'D=-{d} N={n} C={C} thin={thin(d)}')
        for k in range(5,9):
            h,b = limits(d,k)
            print(f'  k={k} comparison={cap(d,k)} H<{h//100000}.{h%100000:05} M<2^{b}')
