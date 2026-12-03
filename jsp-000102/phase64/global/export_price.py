"""Render positive-coefficient Lean tables from the independent physical price certificate."""
import json,sys
from pathlib import Path
from common import prove
HERE=Path(__file__).resolve().parent
def render():
    cert=json.loads((HERE/'common-certificate.json').read_bytes());z=prove(cert)
    rows=[];shift=[0]*256
    for D,B,*bb,w in cert['terms']:
        n=D.bit_count();k=0 if n<6 else (1 if bb[0]==1 else 2)
        ps=[q for q in range(8) if not D>>q&1][:2];i,j=ps if n==6 else (0,1)
        bound=1
        if k:
            roots=sum((x&~D)==B for x in (0,15,51));bound=({1:155,3:152}[roots] if k==1 else 316)
        off=2 if k==1 else 1 if k==2 else 0
        for x in range(256):
            if not x.bit_count()%2 and x&~D==B:shift[x]+=w*off
        rows.append(f'⟨{k},{D},{B},{i},{j},{str(bool(B&1<<i)).lower()},{str(bool(B&1<<j)).lower()},{bound+32*off},{w}⟩')
    maxima=iter(z['site_maxima']);up=[0 if x.bit_count()%2 else 10000000+next(maxima)-shift[x] for x in range(256)]
    assert min(up)>=0
    return ('import Matching64\nnamespace PriceData64\nopen Full62\n'
            'structure Row where\n  kind : Nat\n  dims : Nat\n  base : Nat\n  i : Axis\n  j : Axis\n  a : Bool\n  b : Bool\n  upper : Nat\n  weight : Nat\n'
            'def rows : List Row := [\n'+',\n'.join('  '+r for r in rows)+']\n'
            +'def ceilings : Array Nat := #['+','.join(map(str,up))+']\n'
            +'def degreePrices : Array Nat := #['+','.join(map(str,cert['degree']))+']\n'
            +'def credit : Nat := '+str(cert['credit'])+'\nend PriceData64\n')
if __name__=='__main__':
    src=render();f=HERE/'PriceData64.lean'
    if '--record' in sys.argv:f.write_text(src,encoding='utf-8')
    else:assert f.read_text(encoding='utf-8')==src
