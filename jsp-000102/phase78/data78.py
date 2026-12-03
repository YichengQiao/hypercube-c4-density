"""Translate the disjoint square witnesses to literal addresses and edge masks."""
import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
def face(cs):
    v=min(e//8 for e in cs);i,j=sorted(set(e%8 for e in cs))
    assert v&(1<<i|1<<j)==0
    assert sorted(cs)==sorted([8*v+i,8*v+j,8*(v^(1<<j))+i,8*(v^(1<<i))+j])
    return f'({v},{i},{j})'
def run():
    r=json.loads((D/'triangle/witness.json').read_bytes())
    g=int(r['graph'],16)
    assert g.bit_count()==665 and r['cuts']==[5,6,7]
    lines=['import Pack78','namespace W78',f'def g : Core75.Graph := ({hex(g)}:Nat).testBit']
    for i,b,cs in zip([8]+r['cuts'],[r['to_full']]+r['horizontal'],[r['disjoint']]+r['packs']):
        assert len(set(b))==len(b)==len(cs)
        h=g^sum(1<<e for e in b)
        lines.extend([f'def r{i} : Core75.Graph := ({hex(h)}:Nat).testBit',
            f'def p{i} : List Pack78.Face := ['+','.join(map(face,cs))+']'])
    src=('\n'.join(lines)+'\nend W78\n').encode()
    p=D/'Data78.lean'
    if '--record' in sys.argv:p.write_bytes(src)
    assert p.read_bytes()==src
    print('Reconstructed Lean witness of 665 edges and four packings')
if __name__=='__main__':run()
