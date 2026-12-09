"""Exact LRA constraint generator from the six-point proof's archived signs.py and angles.py.
Used only when regenerating the certificate data, not in Lake builds.
"""
from itertools import combinations, permutations
import z3

def build(n,word,order=None):
    V=range(n); T=list(combinations(V,3)); E=list(combinations(V,2))
    label=dict(zip(T,word)); infinity=n
    S=z3.Solver(); O={t:z3.Bool('o'+''.join(map(str,t))) for t in combinations(range(n+1),4)}
    def ori(ar):
        sign=sum(x>y for i,x in enumerate(ar) for y in ar[i+1:])%2
        t=O[tuple(sorted(ar))]
        return z3.Not(t) if sign else t
    # Choose the lift (x,y,x*x+y*y,1) and its vertical point at infinity (0,0,1,0).
    # det(A,B,C,infinity) = -det(A_xy,B_xy,C_xy), so the Euclidean
    # CCW orientation is the negative of this 4x4 determinant.
    def orientation(a,b,c):return z3.Not(ori((a,b,c,infinity)))
    S.add(orientation(0,1,2))
    for U in combinations(range(n+1),5):
        # In the projective chart for stereographic projection all homogeneous
        # representatives, including infinity, have positive final chart coordinate.
        # The sphere points are extreme, so each affine circuit has a 2/3 sign split.
        circuit=[ori(U[:i]+U[i+1:]) if i%2==0 else z3.Not(ori(U[:i]+U[i+1:])) for i in range(5)]
        for four in combinations(circuit,4):
            S.add(z3.Or(*four),z3.Or(*[z3.Not(t) for t in four]))
    for ij in combinations(range(n+1),2):
        for a,b,c,d in combinations([v for v in range(n+1) if v not in ij],4):
            op=lambda x,y: ori(ij+(x,y))
            gp=[op(a,b)==op(c,d),op(a,c)!=op(b,d),op(a,d)==op(b,c)]
            S.add(z3.Or(gp),z3.Or([z3.Not(t) for t in gp]))
    D={t:z3.Real('d'+''.join(map(str,t))) for t in E}
    dist=lambda a,b:D[tuple(sorted((a,b)))]
    for v in D.values():S.add(v>0)
    S.add(D[0,1]==1)
    colours=sorted(set(word));r={c:z3.Real('r'+c) for c in colours}
    S.add(z3.Distinct(list(r.values())))
    for t in T:
        for a,b in combinations(t,2): S.add(4*r[label[t]]>=D[a,b])
    for i,j in E:
        others=[v for v in V if v!=i and v!=j]
        for k,l in permutations(others,2):
            ck,cl=(label[tuple(sorted((i,j,v)))] for v in [k,l])
            q=dist(i,k)+dist(j,k)-dist(i,j)
            # If |centre_k|>=|centre_l|, the centre_k offset is nonzero and
            # the incircle determinant has sign orient(i,j,l)*sign(q).
            eq=ori((i,j,k,l))==orientation(i,j,l)
            required=z3.And(q!=0,(q>0)==eq)
            if order is None:
                S.add(z3.Implies(r[ck]>=r[cl],required))
            elif order.index(ck)>=order.index(cl):
                S.add(required)
    return S,r


def formula(n,w,seq):
    S,r=build(n,w,seq)
    rank={c:i for i,c in enumerate(seq)} if seq is not None else None
    if seq is not None:
        S.add(*[r[a]<r[b] for a,b in zip(seq,seq[1:])])
    T=list(combinations(range(n),3)); col=dict(zip(T,w))
    def orient(i,j,k):
        a=(i,j,k,n);b=z3.Bool('o'+''.join(map(str,sorted(a))))
        return b if sum(x>y for l,x in enumerate(a) for y in a[l+1:])%2 else z3.Not(b)
    def edge(a,b):return tuple(sorted((a,b)))
    def D(a,b):return z3.Real('d'+''.join(map(str,edge(a,b))))
    def theta(a,b,c): # Angle at a, measured in units of pi.
        j,k=edge(b,c)
        return z3.Real(f't{a}{j}{k}')
    arcs={}
    for tri in T:
        rad=col[tri]
        S.add(z3.Sum([theta(i,*[v for v in tri if v!=i]) for i in tri])==1)
        for i in tri:
            j,k=sorted(set(tri)-{i})
            a=theta(i,j,k);m=arcs.setdefault(((j,k),rad),z3.Real(f'a{j}{k}_{rad}'))
            S.add(m>0,m<=z3.RealVal('1/2'))
            q=D(i,j)+D(i,k)-D(j,k)
            S.add(a==z3.If(q>=0,m,1-m))
    for i in range(n):
        for a,b,c in combinations([v for v in range(n) if i!=v],3):
            am,bm,cm=[theta(i,u,v) for u,v in [(a,b),(b,c),(c,a)]]
            A,B,C=orient(i,a,b),orient(i,b,c),orient(i,c,a)
            S.add(z3.If(A==B,z3.If(B==C,am+bm+cm==2,am+bm==cm),
                        z3.If(B==C,bm+cm==am,cm+am==bm)))
    for ((e,c),a),((f,d),b) in combinations(arcs.items(),2):
        if e==f:
            if rank is None:S.add(a!=b)
            S.add((a>b)==(r[c]<r[d]) if rank is None else (a>b if rank[c]<rank[d] else a<b))
        if c==d:
            S.add((a>b)==(D(*e)>D(*f)),(a==b)==(D(*e)==D(*f)))
        if c!=d and e!=f and (e,d) in arcs and (f,c) in arcs and (rank is None or rank[c]<rank[d]):
            # d alpha / d log(chord) = tan(alpha) in radian units.
            de=a-arcs[e,d]; df=arcs[f,c]-b
            eqs=z3.And((de>df)==(D(*e)>D(*f)),(de==df)==(D(*e)==D(*f)))
            S.add(z3.Implies(r[c]<r[d],eqs) if rank is None else eqs)
    return S

