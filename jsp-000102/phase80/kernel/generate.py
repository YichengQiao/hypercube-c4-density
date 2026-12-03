"""Generate a fixed physical Lean certificate from the phase 57 templates."""
import json,sys,tempfile,re,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
B=HERE.parents[1]/'phase57'
sys.path[:0]=[str(B/'spins'),str(B/'physical')]
import factors as fo,generate_lean as gl,generate_bridge as bg,link_factors as lf
cfg={'qu': [104], 'ou': [19,418,432,521,973,1394], 'no_full': [149,418,420,1394,1405],
     'parity':[4,19,22,25,26,40,47,149,161,164,418,420,421,431,433,434,435,436,447,521,525,528,530,532,973,1030,1032,1034,1394,1405]}
def build(out):
    bg.switches=fo.p.readrow(491)
    bg.sw=fo.T=lf.sw=set(bg.switches)
    dat=fo.factors(cfg)
    stats=fo.optimize(dat)
    assert stats['optimum']==0
    st,end=fo.optimize(dat,True)
    print(len(dat),len(st),len(end),stats['states'],stats['width'],stats['optimum'])
    if len(end)>1:
        st.append(((),end,(),[0],len(st)+len(dat)))
        end=[st[-1][-1]]
    gl.optimize=lambda *args,**kw:(st,end)
    bg.cfg=cfg
    bg.groups={"labelOpp":bg.named_faces("ou"), "labelNoFull":bg.named_faces("no_full"),
               "labelParity":bg.named_faces("parity"),"labelVertices":cfg["qu"]}
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        bg.here=lf.here=lf.spins=gl.HERE=d
        (d/"assemble-helpers.txt").write_bytes((B/"spins/assemble-helpers.txt").read_bytes())
        (d/'small.json').write_text(json.dumps(dict(settings=cfg)))
        gl.make(True)
        bg.generate()
        for name in ('Score401','Excludes401'):
            (d/(name+'.lean')).write_bytes((B/'physical'/(name+'.lean')).read_bytes())
        geo=(B/'physical/Geometry401.lean').read_text(encoding='utf8')
        geo=re.sub(r'def switches : .*','def switches : List Nat := '+str(bg.switches),geo)
        geo=geo[:geo.index('singles.length =')]+'singles.length = 53 := by decide +kernel\nend Physical57.Row401\n'
        (d/'Geometry401.lean').write_text(geo,encoding='utf8')
        leaves=(B/'physical/Leaves401.lean').read_text(encoding='utf8').split('theorem leaf000')[0]
        leaves+='\n'.join(lf.leaf(i,k,x,s) for i,(s,t,k,x) in enumerate(dat))+'\nend Physical57.Row401\n'
        (d/'Leaves401.lean').write_text(leaves,encoding='utf8')
        link=(B/'physical/Link401.lean').read_text(encoding='utf8')
        link=re.sub(r'leaf000.*leaf098',','.join(f'leaf{i:03}'for i in range(len(dat))),link)
        (d/'Link401.lean').write_text(link,encoding='utf8')
        ren={p.stem:(p.stem.replace('401','491') if p.stem.endswith('401') else 'L81'+p.stem)for p in d.glob('*.lean')}
        for p in d.glob('*.lean'):
            txt=p.read_text(encoding='utf8').replace('Row401','Row491').replace('Spin401','Spin491')
            txt=re.sub(r'^import (\w+)',lambda m:'import '+ren.get(m[1],m[1]),txt,flags=re.M)
            (out/(ren[p.stem]+'.lean')).write_bytes(txt.encode())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    with tempfile.TemporaryDirectory() as tmp:
        out=Path(tmp)
        build(out)
        for p in sorted(out.iterdir()):
            q=HERE/p.name
            if '--record' in sys.argv:q.write_bytes(p.read_bytes())
            assert q.read_bytes()==p.read_bytes(),q

