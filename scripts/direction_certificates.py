"""Produce signed Laurent proofs for the orbits excluded by direction guards alone.

Input is verification/five/evidence/geometry.json from the preprint. All output
is untrusted until Erdos831.Laurent.check has reduced in Lean.
"""
from itertools import combinations
from pathlib import Path
import argparse
import json

edges = list(combinations(range(5), 2))
triples = list(combinations(range(5), 3))
zero = (0,) * 9

def unit(i, j):
    k = edges.index(tuple(sorted((i, j))))
    return tuple(int(k == t + 1) for t in range(9))

def combine(*terms):
    return tuple(sum(c*v[i] for c,v in terms) for i in range(len(terms[0][1])))

def guards():
    out = []
    for i,j,k in triples:
        for a,b,c in ((i,j,k),(j,i,k),(k,i,j)):
            out.append(combine((1,unit(a,b)),(-1,unit(a,c))))
    for i,j,k,l in combinations(range(5),4):
        out.append(combine((1,unit(i,k)),(1,unit(j,l)),(-1,unit(i,l)),(-1,unit(j,k))))
    return out

def rows(word):
    rs = []
    for (i,t),(j,u) in combinations(enumerate(triples),2):
        common = sorted(set(t)&set(u))
        if word[i] != word[j] or len(common) != 2:
            continue
        p,q = common
        r, = set(t)-set(u)
        s, = set(u)-set(t)
        rs.append((combine((1,unit(p,r)),(1,unit(p,s)),(-1,unit(q,r)),(-1,unit(q,s))),0))
    return rs

def basis(rs):
    """Integer echelon reduction with a record of row operations."""
    n=len(rs)+1
    mat=[list(v)+[s] for v,s in rs]+[[0]*9+[2]]
    for i,row in enumerate(mat):
        row.extend(int(j==i) for j in range(n))
    piv=[]
    for j in range(10):
        k=len(piv)
        inds=[i for i in range(k,n) if mat[i][j]]
        if not inds: continue
        while inds:
            i=min(inds,key=lambda i:abs(mat[i][j]))
            mat[i],mat[k]=mat[k],mat[i]
            if mat[k][j]<0: mat[k]=[-x for x in mat[k]]
            for i in range(k+1,n):
                q=mat[i][j]//mat[k][j]
                if q: mat[i]=[x-q*y for x,y in zip(mat[i],mat[k])]
            inds=[i for i in range(k+1,n) if mat[i][j]]
        piv.append(j)
    return mat[:len(piv)],piv

def solve(B,v,sign):
    mat,piv=B
    w=list(v)+[sign]
    coeff=[0]*(len(mat[0])-10)
    for j,row in zip(piv,mat):
        q,r=divmod(w[j],row[j])
        if r: return None
        w=[a-q*b for a,b in zip(w,row)]
        coeff=[a+q*b for a,b in zip(coeff,row[10:])]
    if any(w): return None
    return coeff[:-1]

def literal(v):
    return '['+','.join(map(str,v))+']'

def certificate(rs):
    B=basis(rs)
    c=solve(B,zero,1)
    if c is not None: return '(.conflict '+literal(c)+')'
    for i,g in enumerate(guards()):
        c=solve(B,g,0)
        if c is not None: return '(.guard '+str(i)+' '+literal(c)+')'
    # Search the mod-2 kernel of the independent signed basis rows for a
    # monomial whose square equals +1 and whose sign is not determined.
    mat,_=B
    mod={}
    for row in mat:
        w=row[:10]
        for j in range(10):
            if w[j]%2:
                if j not in mod:
                    mod[j]=w
                    break
                w=[x-y for x,y in zip(w,mod[j])]
        else:
            v=tuple(x//2 for x in w[:9])
            if solve(B,v,0) is not None or solve(B,v,1) is not None: continue
            c=solve(B,tuple(x*2 for x in v),0)
            assert c is not None
            pos=certificate([(v,0)]+rs)
            neg=certificate([(v,1)]+rs)
            if pos and neg:
                return '(.split !'+literal(v)+' '+literal(c)+' '+pos+' '+neg+')'
            return None
    return None

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('geometry',type=Path)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    words=json.loads(args.geometry.read_text())['patterns']
    out=['module','','public import Erdos831.DirectionWords','','@[expose] public section','','namespace Erdos831.Laurent','def toricCases : List (List Nat × Cert) := [']
    results=[]
    for word in sorted(words):
        c=certificate(rows(word))
        if c: results.append('  ('+literal(word)+','+c+')')
    out.append(',\n'.join(results)+']')
    out.extend(['theorem toric_checked : toricCases.all (fun (w,c) => check guardRows (wordRows w) c) = true := by decide +kernel','end Erdos831.Laurent'])
    args.out.write_text('\n'.join(out)+'\n')
    print(len(results),'orbits;',args.out.stat().st_size,'bytes')
