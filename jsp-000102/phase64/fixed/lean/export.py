"""Export sparse physical cell tables and weighted incidence records for Lean."""
from pathlib import Path
import sys,json,tempfile
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from solve import first
from hull import setup,cert
from input64 import raw,rows as physical_rows
from tables import LOCAL
def export(where):
    t=first("lean");records=json.loads((HERE.parent/"lp.json").read_bytes())['rows'];out={}
    for i,r in records.items():
        if 'certificate' not in r:continue
        k=int(i);p=r['certificate'];constraints,upper,cells=setup(k,t)
        assert cert(k,t,p)==r['gap']>0
        rows=[];groups={}
        def line(v):return ' '.join(map(str,v))+'\n'
        def add(terms,b,w):
            for j,c in terms:
                if c:groups.setdefault(j,[]).append(c*w)
        for n,w in p['rows']:
            terms,b=constraints[n];add(terms,b,w)
            rows.append(line([b,w]+[z for pair in terms for z in pair]))
        tag=f'{k:02d}';files={tag+'.base':''.join(rows)}
        assert len(cells)==2
        physical_edges=raw.geometry()[0]
        numbers={pair:k for k,pair in enumerate(physical_edges)}
        periods=(0,15,113,126)
        all_orbits=sorted({tuple(sorted(numbers[tuple(sorted((a^s,b^s)))] for s in periods)) for a,b in physical_edges})
        assert len(all_orbits)==112
        files[tag+".orbits"]="".join(line(q) for q in all_orbits)
        axis,ms,_=physical_rows()[k][-1][0];geometry=dict(raw.faces())[axis]
        caps=[]
        for j,((mask,ids,pats),costs) in enumerate(zip(cells,p['cells'],strict=True)):
            terms=[(ids[l],l,c) for l,c in enumerate(costs) if c]
            cap=max(sum(c*((lo>>l&1)+(hi>>l&1)) for _,l,c in terms) for lo,hi in pats)
            caps.append(cap)
            # The first physical cell of the orbit used by the integer support inequality.
            for (v,_),h in zip(geometry,ms):
                if h!=mask:continue
                frame=[tuple(numbers[tuple(sorted((v[a]^s,v[b]^s)))] for s in periods) for a,b in LOCAL]
                if all(all_orbits.index(tuple(sorted(q)))==kk for q,kk in zip(frame,ids)):break
            else:raise AssertionError("Missing physical orbit embedding")
            files[f"{tag}.f{j}"]="".join(line(q) for q in frame)
            add([(a,c) for a,l,c in terms],4*cap,1)
            files[f'{tag}.c{j}']=line([cap]+[a for term in terms for a in term])
            files[f'{tag}.t{j}']=''.join(line(pair) for pair in pats)
        files[tag+'.groups']=''.join(line([j,0,upper[j],*cs]) for j,cs in sorted(groups.items()))
        files['Case'+tag+'.lean']=(HERE/'Case.template').read_text().replace('ID',tag)
        for name,txt in files.items():(where/name).write_bytes(txt.encode())
        out[tag]=dict(maxima=caps,sizes=[len(z[2]) for z in cells],gap=r['gap'])
    return out
if __name__=='__main__':
    from hashlib import sha256
    path=HERE/'data'
    if '--record' in sys.argv:
        path.mkdir(exist_ok=True);out=export(path);print(out)
    else:
        with tempfile.TemporaryDirectory() as wd:
            target=Path(wd);out=export(target)
            assert {p.name:p.read_bytes() for p in path.glob('*') if p.is_file()}=={p.name:p.read_bytes() for p in target.glob('*')}
            print(out)


