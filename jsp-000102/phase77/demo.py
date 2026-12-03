"""Reconstruct the fixed 1366-score shore and its optimum 675 completion."""
from price import *
import json
def idx(u,v):return 8*u+(v^u).bit_length()-1
def row(x,a,b,n):return x+256*a+2048*b+16384*n
def show(rows):return '0x'+format(sum(1<<idx(u,v)for u,v in rows),'x')
def run():
    hex=(D/'both.txt').read_text().split()[-1]
    H,T,tt,z=decode(hex);assert (len(H),len(T),z)==(298,86,1366)
    q=D/'demo.json'
    if '--record'in sys.argv:
        r,p,g=solve(hex,2)
        assert r['up']==r['lo']==675
        q.write_bytes((json.dumps(dict(rows=p,graph=g))+'\n').encode())
    data=json.loads(q.read_bytes())
    g=set(map(tuple,data['graph']));p=data['rows']
    assert len(g)==len(data['graph'])==675
    base=H|{(u,u+128)for u in T}
    assert {e for e in g if e[0]<128}==base
    G={(x,y)for x in range(256)for y in range(x+1,256)if (x^y).bit_count()==1}
    assert g<=G
    for u,v in g:
        for a in range(8):
            w=u^(1<<a)
            if w>v:assert not {(u,w),(w,w+v-u),(v,w+v-u)}<=g
    prices=[row(u,(v^u).bit_length()-1,7,100000)for u,v in sorted(tt&H)]
    loads=Counter()
    for i,w in p.items():
        assert type(w)==int and w>0 and 0<=int(i)<672
        f=ss[int(i)]
        for e in f:assert e not in tt&H;loads[e]+=w
        (x,u),(_,v)=f[:2]
        prices.append(row(x+128,(u^x).bit_length()-1,(v^x).bit_length()-1,w))
    low=sum(p.values())-sum(max(0,x-100000) for x in loads.values())
    assert len(H)+len(T)+448-len(H&tt)-(low+99999)//100000==675
    content='import Std\nnamespace Demo77\ndef seed : Nat := '+show(base)+'\ndef winner : Nat := '+show(g)+'\ndef prices : List Nat := '+str(sorted(prices))+'\nend Demo77\n'
    dest=D/'Data77.lean'
    if '--record'in sys.argv:dest.write_bytes(content.encode())
    assert content.encode()==dest.read_bytes()
    print(z,len(prices),len(g))
if __name__=='__main__':run()
