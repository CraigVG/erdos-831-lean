"""Measure the size of explicit Q-ideal membership identities for a five-point orbit.

Run next to verification/five/verify_direct_zw.py from preprint v1.0.1, or put
that directory on PYTHONPATH. This generator is outside the trusted proof.
"""
import argparse
import subprocess
from pathlib import Path
from verify_direct_zw import build_zw_polys

parser = argparse.ArgumentParser()
parser.add_argument("word")
parser.add_argument("output", type=Path)
args = parser.parse_args()
equations, guards = build_zw_polys(tuple(map(int, args.word)))
program = r'''
LIB "elim.lib";
ring R=0,(z2,z3,z4,w2,w3,w4),dp;
option(redSB);
short=0;
ideal I=EQUATIONS;
list G=GUARDS;
ideal S=std(I);
ideal J;
poly g;
int i,j,k,e;
matrix L;
poly f;
for(i=1;i<=size(G);i++){
  g=G[i]; J=std(sat(S,ideal(g))[1]);
  if(size(reduce(J,S))==0){continue;}
  for(j=1;j<=size(J);j++){
    f=J[j]; e=0;
    while(reduce(f,S)!=0){ f=f*g; e++; }
    L=lift(I,ideal(f));
    poly chk=0;
    for(k=1;k<=size(I);k++){chk=chk+I[k]*L[k,1];}
    if(chk!=f){print("ERROR");quit;}
    print("GEN "+string(i)+" "+string(j)+" "+string(e)+" "+string(J[j]));
    for(k=1;k<=size(I);k++){
      if(L[k,1]!=0){print("MUL "+string(k)+" "+string(L[k,1]));}
    }
    kill chk;
  }
  I=J; S=J;
  if(reduce(1,S)==0){print("UNIT");break;}
}
quit;
'''.replace("EQUATIONS", ",".join(equations)).replace("GUARDS", ",".join(guards))
with args.output.open("w") as output:
    subprocess.run(["Singular", "-q"], input=program, text=True, stdout=output,
                   stderr=subprocess.STDOUT, timeout=180, check=True)
if args.output.read_text().splitlines()[-1:] != ["UNIT"]:
    raise RuntimeError("No complete unit certificate")
