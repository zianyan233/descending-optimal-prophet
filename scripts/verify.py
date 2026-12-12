"""Exact symbolic identities and independent finite certificates. No floating point."""
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import prod
import sympy as s


def eq(x, y):
    assert s.cancel(s.expand(x-y)) == 0, (x, y)


def algebra():
    a,b,c,v,r,k,z,u,p,q,x,y,l,m,n,w,t,h = s.symbols('a b c v r k z u p q x y l m n w t h', positive=True)
    # Two stop-loss compositions, then a zero-continuation put/call conversion.
    eq(((a*x)/b-b*y/b)*b, a*x-b*y)
    eq((v+b+x)-(v+a+y), (b-y)-(a-x))
    eq(r*(m/r+(m-m/r)+x)-(r*m+y), r*x-y)
    eq((r*m+p*(n+q*v))-(m+p*(r*n+q*v)), (r-1)*(m-p*n))
    eq(p*h-(1-p)*(p*h+(1-p)*l), p**2*h-(1-p)**2*l)
    eq(p*x+(1-p)*(q*y+(1-q)*v)-q*y-(1-q)*(p*x+(1-p)*v), p*q*(x-y))
    eq(c*(m/(t/c))/c, c*m/t)
    eq((m+t*p)/(t*p), 1+m/(t*p))
    eq(s.diff(s.log(s.Function('d')(s.exp(z))), z).subs(s.exp(z), t).doit(),
       t*s.diff(s.Function('d')(t),t)/s.Function('d')(t))
    # Tie interpolation at one atom and adjacent fixed cut advantage.
    eq((m+z*t*p)+(1-q-z*p)*v, (1-z)*(m+(1-q)*v)+z*((m+t*p)+(1-q-p)*v))
    eq(h*(1-w)+w*(p*h+z*m)-h*(1-w*(1-p)), w*z*m)
    # Finite horizon recurrence, removal and prefix differences.
    eq((m+z*u)-q*u-w, m-w-(q-z)*u)
    eq((m*a+z*b)-q*(m*a+z*c)-w*t - z*(b-q*c-w*t),
       m*a*(1-q)-(1-z)*w*t)
    eq((1-z)*(m+z*u), m*(1-z*x)+z*((1-z)*u-m*(1-x)))
    eq((w+p*t+(z-p)*v)-(w+z*v), p*(t-v))
    # The extra top term in the layer integral.
    eq(1-(1-p)*x,p+(1-p)*(1-x))
    # Logarithmic coordinates. Differentiate a normalized log value and B=M/F.
    C,M,f = s.symbols('C M f', positive=True)
    F=v*C+M
    A=v*C/F
    B=M/F
    K=1+v*f/C+v**2*f/M
    eq(A-1,-B)
    eq(v*((-v*f)*F-M*C)/F**2,-K*A*B)
    eq((1/A+1/B)*K*A*B,K)
    # Check stationary elimination, Rolle identity and the full second derivative.
    X,Y,S,T,i,j,m1,n1,d1,d2 = s.symbols('X Y S T i j m1 n1 d1 d2',positive=True)
    st={S:X*(1-Y)/(1-X*Y),T:Y*(1-X)/(1-X*Y)}
    eq((S-X*(1-T)).subs(st),0)
    eq((T-Y*(1-S)).subs(st),0)
    eq(((1-S)/S*X/(1-X)**2).subs(st),1/((1-X)*(1-Y)))
    eq(((1-T)/T*Y/(1-Y)**2).subs(st),1/((1-X)*(1-Y)))
    eq(m1*(1+X)-i-X*i,(m1-i)*(1+X))
    ds,dt=d1-Y*d2,d2-X*d1
    dP=-Y*d2-S*ds+X*d1+T*dt
    eq(dP,d1*(X*(1-T)-S)+d2*(T-Y*(1-S)))
    curv=sum(dP.diff(var)*(-kv*var*(1-var))*dv
             for var,kv,dv in [(X,i,d1),(Y,j,d2),(S,m1,ds),(T,n1,dt)])
    eq(curv,-i*X*(1-X)*(1-T)*d1**2+j*Y*(1-Y)*(1-S)*d2**2+
       m1*S*(1-S)*ds**2-n1*T*(1-T)*dt**2)
    D=m1-n1
    xx=S*(-(1-X)*(i-m1)+X*T*D)
    yy=T*(-(1-Y)*(n1-j)+Y*S*D)
    xy=-S*T*D
    eq((curv-d1**2*xx-d2**2*yy-2*d1*d2*xy).subs(st),0)
    eq(xx+yy+2*xy,-S*(1-X)*(i-m1)-T*(1-Y)*(n1-j)+S*T*(X+Y-2)*D)
    eq(s.diff((x-r)/(x-1),x),(r-1)/(x-1)**2)
    # Generalized gamma reciprocal Laplace transforms and log-density crossing.
    I = s.Function('I')(y)
    eq(s.diff(1/I,y,2), (2*I.diff(y)**2-I*I.diff(y,2))/I**3)
    eq(s.diff((k-1)*s.log(1-z)+y*z,z,2), -(k-1)/(1-z)**2)
    eq(s.diff((k-1)*s.log(1+z)-y*z,z,2), -(k-1)/(1+z)**2)
    eq(s.diff((2*k+1)*z-m**p*(s.exp(p*z)-s.exp(-p*z)),z,2),
       -m**p*p**2*(s.exp(p*z)-s.exp(-p*z)))
    # Change of variable for the two tail ratios, after factoring exp(-y).
    zz=s.symbols("zz",positive=True)
    for extra in [0,1]:
        power=x*zz**(1/p)
        eq(s.powsimp(s.expand_power_base(power**(k-1+extra)*s.diff(power,zz),force=True),
                     force=True).simplify(), x**(k+extra)/p*zz**((k+extra)/p-1))
    for side in [-1,1]:
        eq(s.exp(-y*(1+side*z)).expand(), s.exp(-y)*s.exp(-y*side*z))
    # Power CDF and Pareto tail integrals by differentiation.
    eq(s.diff((k+x**(k+1))/(k+1),x), x**k)
    eq(s.diff(x**(1-k)/(k-1),x), -x**(-k))
    eq((x+x**(1-k)/(k-1)-x)*x**k+x, k*x/(k-1))
    eq(s.expand_power_base((y/r)**k*v**k-z**k*(v/r)**k, force=True), v**k/r**k*(y**k-z**k))
    assert 2*Q(2)==4 and 4+Q(1,4)==Q(17,4)
    print('Symbolic swap, tie, scale, derivative, convexity and tail identities passed.')


def E(X, fn):
    return sum(p*fn(x) for x,p in X)


def F(X,c,v):
    return E(X,lambda x: max(c*x,v))


def dp(X,cs):
    v=Q(0)
    for c in reversed(cs):
        v=F(X,c,v)
    return v


def pair(X):
    mu=E(X,lambda x:x)
    knots={Q(1)}|{mu/x for x,p in X if 0<x<=mu}
    return all(dp(X,[r,1])>=dp(X,[1,r]) for r in knots)


def boundary(X):
    if len(X)==1 or (len(X)==2 and X[0][0]==0):
        return True
    H,p=X[-1]
    return pair(X) and p*H >= (1-p)*sum(x*prob for x,prob in X[-2:])


def coefficients(X):
    """Return linear forms in r, v and 1 for both compositions."""
    lines=[(sum(x*p for x,p in X[i:]), sum(p for x,p in X[:i])) for i in range(len(X)+1)]
    return ([(m,p*q,p*n) for m,p in lines for n,q in lines],
            [(p*n,p*q,m) for m,p in lines for n,q in lines])


def lp_check(X):
    # On each cell of the forward maximum the advantage of any reversed
    # piece is affine. Check vertices, including the unbounded rays by slope.
    forward, reverse=coefficients(X)
    B=X[-1][0]
    mu=E(X,lambda x:x)
    assert all(g[0]<=mu for g in reverse)
    assert max(g[0] for g in forward)==mu
    one=Q(1)
    zero=Q(0)
    for f in forward:
        faces=[(one,zero,-one),(zero,one,zero),(zero,-one,B)]
        faces += [tuple(a-b for a,b in zip(f,g)) for g in forward if g!=f]
        for (a,b,c),(d,e,h) in combinations(faces,2):
            det=a*e-d*b
            if not det:
                continue
            r=(b*h-e*c)/det
            v=(d*c-a*h)/det
            if any(x*r+y*v+z<0 for x,y,z in faces):
                continue
            val=lambda g:g[0]*r+g[1]*v+g[2]
            assert val(f)==F(X,r,F(X,1,v))
            assert max(map(val,reverse))==F(X,1,F(X,r,v))
            if val(f)<max(map(val,reverse)):
                return False
    return True


def stats(X,c,t,coin):
    prob=lambda x: Q(1) if x*c>t else coin if x*c==t else Q(0)
    p=E(X,prob)
    m=E(X,lambda x: prob(x)*x*c)
    return (p,m/p if p else Q(0))


def score(L):
    v=Q(0)
    for p,s0 in reversed(L):
        v=p*s0+(1-p)*v
    return v


def layer(L):
    heights=sorted({Q(0)}|{s0 for _,s0 in L})
    return sum((y-x)*(1-prod(1-p for p,m in L if m>=y)) for x,y in zip(heights,heights[1:]))


def st(X,cs,t,coins):
    L=[stats(X,c,t,coin) for c,coin in zip(cs,coins)]
    assert layer(L)==score(sorted(L,key=lambda z:-z[1]))==max(map(score,permutations(L)))
    return score(L)


def thresholds(X,cs):
    cuts=sorted({x*c for x,p in X for c in cs}|{Q(0)})
    cuts+= [(a+b)/2 for a,b in zip(cuts,cuts[1:])]+[cuts[-1]+1]
    common=[max(st(X,cs,t,[b]*len(cs)) for t in cuts) for b in [Q(0),Q(1)]]
    individual=max(st(X,cs,t,b) for t in cuts for b in product([Q(0),Q(1)],repeat=len(cs)))
    assert common[0]==common[1]
    return common[0],individual


def horizon(X,n):
    # Work with the limiting list. Realize a split of a distinct level
    # by perturbing the scales in decreasing order.
    pos=[(x,p) for x,p in X if x>0]
    m=E(X,lambda x:x)
    z=1-sum(p for x,p in pos)
    U=m*(1-z**(n-1))/(1-z)
    desc=free=Q(0)
    endpoints=[]
    for t,p in pos:
        low=stats(X,Q(1),t,Q(1))
        high=stats(X,Q(1),t,Q(0))
        B=[score([low]*i+[high]*(n-i)) for i in range(n+1)]
        for i in range(n):
            assert B[i+1]-B[i]==(1-low[0])**i*p*(t-score([high]*(n-1-i)))
        assert max(B)==max(B[0],B[n])
        endpoints.extend([B[0],B[n]])
        desc=max(desc,max(B))
        free=max([free]+[layer([low]*i+[high]*(n-i)) for i in range(n+1)])
    assert max(endpoints)==desc
    assert (desc==free)==(U<=pos[0][0])


def finite():
    A=list(zip(map(Q,[0,1,3]),[Q(1,2),Q(3,8),Q(1,8)]))
    B=[(Q(1),Q(1,2)),(Q(3),Q(1,2))]
    a=Q(101,100)
    assert pair(A) and not boundary(A) and boundary(B)
    assert dp(A,[a,1,1])==Q(2181,1600)<Q(4371,3200)==dp(A,[1,a,1])
    for X,desc,other,d,w in [
        (A,[a,a,1],[1,a,a],Q(1059,800),Q(8763,6400)),
        (B,[a,1],[1,a],Q(453,200),Q(251,100))]:
        assert thresholds(X,desc)==(d,d)
        assert st(X,other,Q(201,200),[Q(0)]*len(other))==w>d
        assert thresholds(X,other)==(w,w)
        print('ST',desc,d,other,w)
    # Independent exact LP checks for 1, 2, 3 levels including zero.
    examples=[A,B,[(Q(3),Q(1))]]
    for n in [2,3]:
        for vals in combinations([0,1,2,5],n):
            for weights in [(1,)*n, tuple(range(1,n+1)),tuple(range(n,0,-1))]:
                examples.append([(Q(x),Q(w,sum(weights))) for x,w in zip(vals,weights)])
    for X in examples:
        assert boundary(X)==lp_check(X), X
        for n in range(2,7):
            horizon(X,n)
    print('Verified both n=2 DP and n=3 gaps, and',len(examples),'polyhedral checks and', len(examples)*5, 'horizon checks.')
    e=Q(1,1000)
    mu=(1-e*e)/2
    assert mu>Q(49,100) and mu/(2*e)>1/(5*e)
    assert (Q(1,20)-10*e)*(mu**2-Q(1,20))>2*Q(1,20)**2
    assert (Q(1,2)-e**2)/(1-e)/e < ((1+2*e)/2)/(e*(1+e/4))
    print('Perturbed uniform constants and strict inversion passed.')


if __name__=='__main__':
    algebra()
    finite()
