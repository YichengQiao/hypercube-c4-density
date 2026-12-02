"""Independent, standard-library LRUP reader for the fixed certificate (no RAT hints)."""
import argparse,gzip,hashlib,json,time
from pathlib import Path
HERE=Path(__file__).resolve().parent

def check(raw,lines):
    header,*body=raw.splitlines()
    p,cnf,nv,nc=header.split();n=int(nv);m=int(nc)
    assert (p,cnf)==(b'p',b'cnf') and m==len(body)
    clauses={}
    for i,line in enumerate(body,1):
        lits=tuple(map(int,line.split()))
        assert lits[-1]==0 and all(0<abs(x)<=n for x in lits[:-1])
        clauses[i]=lits[:-1]
    add=remove=steps=0;last=m;end=False
    for line in lines.splitlines():
        fields=line.split();idx=int(fields[0])
        assert not end
        if fields[1]==b'd':
            assert idx==last and fields[-1]==b'0'
            for s in fields[2:-1]:
                del clauses[int(s)];remove+=1
            continue
        assert idx>last and fields[-1]==b'0';last=idx
        pivot=fields.index(b'0',1)
        derived=tuple(map(int,fields[1:pivot]))
        assume={-k for k in derived}
        assert all(0<abs(k)<=n and k not in assume for k in derived)
        hints=list(map(int,fields[pivot+1:-1]));assert hints
        for pos,h in enumerate(hints):
            assert h>0
            current=clauses[h]
            assert not any(lit in assume for lit in current)
            surviving=[lit for lit in current if -lit not in assume]
            if pos+1==len(hints):
                assert not surviving
            else:
                assert len(surviving)==1
                assume.add(surviving[0])
        clauses[idx]=derived;steps+=len(hints);add+=1;end=not derived
    assert end
    return {'original_clauses':m,'last_derived_id':last,'LRUP_additions':add,'deleted_clause_ids':remove,
            'ordered_propagation_hints':steps,'RAT_steps':0}

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--record',action='store_true');args=parser.parse_args()
    st=time.process_time();raw=gzip.decompress((HERE/'401.cnf.gz').read_bytes());proof=gzip.decompress((HERE/'401.lrat.gz').read_bytes())
    out=check(raw,proof);out['cnf_sha256']=hashlib.sha256(raw).hexdigest();out['lrat_sha256']=hashlib.sha256(proof).hexdigest()
    # The verifier must reject a purported empty clause with no hints.
    try:check(b'p cnf 1 1\n1 0\n',b'2 0 0\n')
    except AssertionError:pass
    else:raise AssertionError('Negative control accepted')
    rec=HERE/'lrat-check.json'
    if args.record:rec.write_text(json.dumps({'checked':out,'cpu_s':time.process_time()-st},indent=1)+'\n')
    assert out==json.loads(rec.read_bytes())['checked'];print(out,time.process_time()-st)
