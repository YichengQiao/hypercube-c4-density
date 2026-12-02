"""Extract the exact core from the original DIMACS and densely renumber positive RUP hints."""
from pathlib import Path
import argparse,gzip,hashlib,json
from collections import Counter

H=Path(__file__).resolve().parent
def stream(n):return gzip.decompress((H.parent/'spins'/n).read_bytes())
def clauses(raw):
    lines=[line.split() for line in raw.splitlines() if line.strip() and not line.lstrip().startswith(b'c')]
    head=lines[0]
    assert len(head)==4 and head[:2]==[b'p',b'cnf']
    variables,count=map(int,head[2:])
    rows=[]
    for tokens in lines[1:]:
        values=list(map(int,tokens))
        assert values and values[-1]==0 and all(0<abs(x)<=variables for x in values[:-1])
        rows.append(values[:-1])
    assert len(rows)==count
    return rows

def generate(folder):
    folder=Path(folder)
    raw=stream('401.cnf.gz');original=clauses(raw)
    orig_proof=stream('401.lrat.gz');ps=[]
    assert hashlib.sha256(raw).hexdigest()=='d1e3359f1c7366c0163a90542cd087952cfd4e25b5e26000b53a735a49be394b'
    assert hashlib.sha256(orig_proof).hexdigest()=='07f29762239983607644f1aef2b7418e61ca2af0d6a91a1f6bc781bef95e1ba3'
    for l in orig_proof.splitlines():
        bits=l.split()
        if bits[1]==b'd':continue
        vals=list(map(int,bits));i=vals.index(0);assert vals[-1]==0 and all(y>0 for y in vals[i+1:-1])
        ps.append((vals[0],vals[1:i],vals[i+1:-1]))
    n=len(original)
    deps={ps[-1][0]};assert not ps[-1][1]
    for k,cl,h in reversed(ps):
        if k in deps:deps.update(h)
    live=sorted(v for v in deps if v<=n)
    compact={k:i for i,k in enumerate(live,1)}
    rows=[original[k-1] for k in live]
    reference=clauses(stream('401-core.cnf.gz'))
    assert Counter(tuple(sorted(c)) for c in rows)==Counter(tuple(sorted(c)) for c in reference)
    # DIMACS variable labels are left unchanged. Only statement-number gaps and deletions disappear.
    output=[];lists={k:original[k-1] for k in live};hints=0
    for k,cl,hs in ps:
        if k not in deps:continue
        falsified=set(cl);conflict=False
        for h in hs:
            rest=[l for l in lists[h] if l not in falsified]
            if not rest:conflict=True;break
            assert len(rest)==1,(k,h,rest)
            falsified.add(-rest[0])
        assert conflict,k
        compact[k]=len(compact)+1
        lists[k]=cl
        output.append(' '.join(map(str,[compact[k],*cl,0,*[compact[v] for v in hs],0])))
        hints+=len(hs)
    assert len(live)==2635 and len(output)==5379
    def plain(data):return ('\n'.join(data)+'\n').encode()
    body=plain(' '.join(map(str,c)) for c in rows)
    proof=plain(output)
    # Create an exact linked list of original 1-based clause positions.
    files={'core.txt':body,'core.ids':plain(map(str,live)),'dense.lrat':proof,
           'full.txt':plain(' '.join(map(str,c)) for c in original)}
    for name,data in files.items():(folder/name).write_bytes(data)
    return {'original_clause_count':n,'core_clause_count':len(live),'variables':max(abs(x) for c in original for x in c),
            'learned':len(output),'hint_references':hints,'original_cnf_sha256':hashlib.sha256(raw).hexdigest(),
            'original_lrat_sha256':hashlib.sha256(orig_proof).hexdigest(),
            'sha256':{k:hashlib.sha256(v).hexdigest() for k,v in files.items()}}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('directory',type=Path);args=ap.parse_args()
    print(json.dumps(generate(args.directory),indent=2))

