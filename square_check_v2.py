#!/usr/bin/env python3
"""Finite certificates for the candidate proof concerning Heddon 7.1.

Python 3.10+ standard library. No network, no input files, no floats.
This checks the finite inequalities in the note, not the whole proof.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache, total_ordering
from itertools import combinations, product
from math import comb


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def halfspaces():
    # All constraints are a . y <= b, represented by (a0,...,a5,b).
    for i in range(4):
        for sign in (-1, 1):
            row = [0]*7
            row[i], row[6] = sign, int(sign == 1)
            yield tuple(row)
        for a, b, c in ((1,-1,-1), (-1,1,-1), (-1,-1,1)):
            row = [0]*7
            row[i], row[(i+1)%4], row[4+i%2] = a, b, c
            yield tuple(row)


def solve(rows):
    # Fraction-free forward elimination and rational back substitution.
    a = [list(row) for row in rows]
    for i in range(6):
        pivot = next((j for j in range(i, 6) if a[j][i]), None)
        if pivot is None:
            return None
        a[i], a[pivot] = a[pivot], a[i]
        for j in range(i+1, 6):
            p, q = a[i][i], a[j][i]
            if q:
                for k in range(i, 7):
                    a[j][k] = p*a[j][k] - q*a[i][k]
    x = [Q(0)]*6
    for i in reversed(range(6)):
        x[i] = (Q(a[i][6])-sum(a[i][j]*x[j] for j in range(i+1,6)))/a[i][i]
    return tuple(x)


def polytope():
    constraints = list(halfspaces())
    require(len(constraints)==20, "halfspaces")
    vertices = set()
    tested = set()
    for rows in combinations(constraints,6):
        v = solve(rows)
        if v is not None and v not in tested:
            tested.add(v)
            if all(sum(a*x for a,x in zip(row[:6],v)) <= row[6]
                   for row in constraints):
                vertices.add(v)
    expected = {v for v in product(*([range(2)]*4+[range(3)]*2))
                if all(abs(v[i]-v[(i+1)%4]) <= v[4+i%2] <= v[i]+v[(i+1)%4]
                       for i in range(4))
                and not (sum(v[:4])==4 and 1 in v[4:])}
    require(vertices==expected and len(vertices)==15, "vertex set")
    print("Active sets:",comb(20,6),"  vertices:",len(vertices))
    return sorted(expected)


def as_k(x):
    require(isinstance(x,(int,Q,K)), "non-exact input")
    return x if isinstance(x,K) else K(Q(x),Q(0))


@total_ordering
@dataclass(frozen=True, eq=False)
class K:
    """a+b*sqrt(2), exactly."""
    a: Q
    b: Q

    def __add__(self, x):
        x=as_k(x)
        return K(self.a+x.a,self.b+x.b)
    __radd__=__add__

    def __neg__(self):
        return K(-self.a,-self.b)

    def __sub__(self,x):
        return self+(-as_k(x))

    def __rsub__(self,x):
        return as_k(x)+(-self)

    def __mul__(self,x):
        x=as_k(x)
        return K(self.a*x.a+2*self.b*x.b, self.b*x.a+self.a*x.b)
    __rmul__=__mul__

    def __truediv__(self,x):
        x=as_k(x)
        v=self*K(x.a,-x.b)
        norm=x.a*x.a-2*x.b*x.b
        return K(v.a/norm,v.b/norm)

    def __eq__(self,x):
        x=as_k(x)
        return self.a==x.a and self.b==x.b

    def __lt__(self,x):
        v=self-x
        a,b=v.a,v.b
        if b==0:
            return a<0
        if b>0:
            return a<0 and a*a>2*b*b
        return a<=0 or a*a<2*b*b

    def upper(self):
        return self.a+self.b*(HI if self.b>=0 else LO)


LO=Q(1414213562373095,10**15)
HI=LO+Q(1,10**15)
require(0<LO and LO**2<2<HI**2,"sqrt bound")
root=K(Q(0),Q(1))
t=root-1
s=(1-t)/2
w=[s]*4+[t]*2
levels=[as_k(0),as_k(1),4*s,root,3*s+2*t,as_k(2),2*root]


def cost(row):
    return sum(x*y for x,y in zip(w,row))


def slices(V):
    require(all(x<y for x,y in zip(levels,levels[1:])), "order")
    costs=[cost(v) for v in V]
    require([costs.count(c) for c in levels]==[1,4,1,2,4,2,1], "prices")
    for c in levels:
        base=[v for v in V if cost(v)==c]
        mixed=[]
        for u,a in zip(V,costs):
            for v,b in zip(V,costs):
                if a<c<b:
                    f=(c-a)/(b-a)
                    y=tuple(x+f*(z-x) for x,z in zip(u,v))
                    require(cost(y)==c,"chord price")
                    mixed.append(y)
        yield base,mixed


@lru_cache(None)
def upper_exp_rational(x):
    # For 0<=r<=9, the omitted series after degree 44 starts
    # at term 45, and successive term ratios are <=r/46.
    r=abs(x)
    require(r<=9,"exponent range")
    term=p=Q(1)
    for n in range(1,45):
        term*=r/n
        p+=term
    ub=1/p if x<0 else p+term*(r/45)/(1-r/46)
    return Q(-((-ub*10**12)//1),10**12)


def exp_up(x):
    h=as_k(x).upper()
    h=Q(-((-h*10**9)//1),10**9)
    return upper_exp_rational(h)


def summary(x):
    # Report a rational upper bound rounded upward to 6 decimal places.
    n=-((-as_k(x).upper()*10**6)//1)
    return f"{n//10**6}.{n%10**6:06d}"


def scalars():
    require(exp_up(Q(7,10)*levels[4]/2)<2, "Taylor remainder")
    require(exp_up(-2)<Q(1,7),"tanh 1 via exp")
    require(exp_up(Q(17,5))<32, "side tail start")
    X=Q(31**2,32)
    require(t>Q(2,5) and (1+Q(2,9)*X*(X+4))**2>(1+X/4)**5, "side at 32")
    require(s<Q(3,10) and t>s>0, "weights")
    r=Q('0.7')
    g=16*t/9
    require(g*(r*r/2-r**4/12)>r*r/3, "first line value")
    require(g*(r-r**3/3)>(Q('.29')-r*r/3)/(1-r),"first line slope")
    # cosh 1 > 1+1/2+1/24 and exp(2)>7 imply log cosh 1>.43, tanh 1>.75.
    require(exp_up(Q('.43'))<1+Q(1,2)+Q(1,24), "cosh 1")
    require(g*Q('.43')>Q('.31') and g*Q('.75')>Q('.55'),"second line")
    require(Q('.31')+Q('.55')/2>Q('.58'),"second endpoint")
    require(1>(4+s/2)*Q(6,25), "side harmonic mean")
    for p,k,cap in [('1.51',Q(2,9),'3.64'),('1.44',Q(6,25),'3.66')]:
        p,cap=Q(p),Q(cap)
        require(exp_up(-p)<k, "log k")
        require(t*(3-p)>Q('.58') and t*(Q('10.30')-p)>cap,"matching line")
        require(Q('5.15')-p>=cap,"side line")
    print("Scalar inequalities: OK")


def family_checks(menus):
    base,strict=menus[1]
    require(len(strict)==10, "layer one")
    for y in strict:
        require(all(0<=v<=1 for v in y),"side coordinates")
        require(cost([exp_up(Q('3.4')*(v-1)) for v in y])<Q(4,5),"side mixed")
    base,strict=menus[5]
    require(len(strict)==12, "layer two")
    for y in strict:
        a=[1-v for v in y[:4]]
        b=[v-1 for v in y[4:]]
        require(all(0<=v<=Q(3,4) for v in a+b) and sum(b)<=Q(5,6),"match mixed")
        require(s*sum(a)==t*sum(b),"match identity")
    print("Strict chords at 1 and 2: OK")


def moment_checks(menus):
    for i,rounded in ((2,".248033"),(3,".266169"),(4,".332318")):
        c=levels[i]
        vals=[]
        for y in menus[i][0]+menus[i][1]:
            z=[u-c/2 for u in y]
            require(all(-c/2<=x<=c/2 for x in z) and cost(z)==0,"center")
            m2=cost([x*x for x in z])
            m3=cost([x*x*x for x in z])
            m4=cost([x*x*x*x for x in z])
            vals.append(m2/2+Q('0.7')*max(m3,as_k(0))/6+Q('0.98')*m4/24)
        require(len(vals)=={2:46,3:44,4:28}[i],"candidate row count")
        require(max(vals)<=Q(rounded)<Q(1,3),"small L")
        print("Layer",i,"rows",len(vals),"moment upper",summary(max(vals)))


# id, L, a, b, case, claimed strict bound (all decimals exact)
TABLE="""
2 1    .70  .70  all     .29
3 1    .75  .94  all     .29
4 1    .86  1.18 all     .29
2 1.50 1.10 1.17 all     .58
3 1.50 1.15 1.54 all     .58
4 1.50 1.30 1.94 all     .58
2 5.15 4.62 5.17 all     3.66
2 5.15 4.47 5.34 unmarked 3.64
2 5.15 4.75 4.94 marked3 3.64
3 5.15 4.62 6.45 all     3.64
4 5.15 4.66 8.09 all     3.64
"""


def tangent_checks(menus):
    ceilings = """.233971 .241400 .283506 .505529 .507868 .576141
                  3.657167 3.630417 3.625401 3.477272 3.381377""".split()
    require(len(ceilings)==len(TABLE.strip().splitlines())==11,"tangent table length")
    for line,ceiling in zip(TABLE.strip().splitlines(),ceilings):
        layer,L,a,b,kind,limit=line.split()
        i=int(layer)
        c=levels[i]
        l,a,b=map(Q,(L,a,b))
        def H(y):
            return 4*s*a+2*t*b-c*l-2+cost([exp_up(l*x-v)
                       for x,v in zip(y,[a]*4+[b]*2)])
        base,strict=menus[i]
        all_max=max(map(H,base+strict))
        if kind=='all':
            result=all_max
        else:
            require(i==2 and base==[(1,1,1,1,0,0)],"marked point")
            if kind=='unmarked':
                result=max(map(H,strict))
            else:
                require(kind=='marked3',"case")
                require(H(base[0])<Q("3.378") and all_max<Q("3.750"),"marked split")
                result=(H(base[0])+2*all_max)/3
        require(result<=Q(ceiling)<Q(limit),line)
        print("Layer",i,"L",L,kind,summary(result),"<",limit)


if __name__=="__main__":
    vs=polytope()
    menus=list(slices(vs))
    scalars()
    family_checks(menus)
    moment_checks(menus)
    tangent_checks(menus)
    print("PASS: all finite certificates. Analytic steps remain for human review.")
