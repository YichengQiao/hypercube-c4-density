"""Merge geometric rows and the actual SAT/UNSAT orbit receipts by physical isometry."""
import argparse, collections, gzip, json, time
from pathlib import Path
from terminal import D,sha,ordered

def read(f):
    return json.loads(gzip.decompress(f.read_bytes()))

def sorted_orbit(h, ds):
    moves=[(1<<i,sum(1<<v for v in range(64) if not v>>i&1),0) for i in range(6)]
    for i in range(5):
        if ds[i]==ds[i+1]:
            d=1<<i;l=sum(1<<v for v in range(64) if v>>i&3==1)
            moves.append((d,l,((1<<64)-1)^(l|l<<d)))
    seen={h};queue=[h]
    for word in queue:
        for d,l,s in moves:
            move=(word&s)|((word&l)<<d)|((word>>d)&l)
            if move not in seen:seen.add(move);queue.append(move)
    return seen

def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    t=time.process_time();sources={};out=[];frequencies=collections.Counter()
    residual=read(D/'residual.json.gz')['checked']
    positives=read(D/'controls.json.gz')['checked']['witnesses']
    sources['controls.json.gz']=sha((D/'controls.json.gz').read_bytes())
    by={(r['case'],int(r['holes'],16)):r['status'] for r in residual}
    sources['residual.json.gz']=sha((D/'residual.json.gz').read_bytes())
    for minimum in (39,40,41):
        base=D/f'rows-{minimum}.json.gz';quota=D/f'quota-{minimum}.json.gz'
        r=read(base)['checked'];q=read(quota)['checked'];assert q['input_sha']==sha(base.read_bytes())
        sources[base.name]=sha(base.read_bytes());sources[quota.name]=sha(quota.read_bytes())
        for idx,ds in enumerate(r['near_sextuples']):
            ids=[i for i in q['ids'] if r['rows'][i][0]==idx]
            equiv=collections.defaultdict(list)
            for i in ids:
                _,h,*v=r['rows'][i];s,w=ordered({'holes':str(int(h,16)),'degrees':v});assert list(s)==ds
                equiv[w].append(i)
            flags={i:'untested' for i in ids}
            paths=list(D.glob(f'term-{minimum}-{idx}*.json.gz'))
            for path in sorted(paths):
                inp=read(path)['checked']
                if inp['degrees']!=ds:continue
                assert inp['sha']==sources[base.name]
                if 'quota_sha' in inp:assert inp['quota_sha']==sources[quota.name]
                sources[path.name]=sha(path.read_bytes())
                for rec in inp['cases']:
                    h=int(rec['holes'],16);status=rec['answer']
                    if status is None:status=by.get((f'{minimum}-{idx}',h))
                    label='sat' if status is True else 'unsat' if status is False else 'unknown'
                    orbit=sorted_orbit(h,ds)
                    covered=[i for w in orbit for i in equiv.get(w,[])]
                    if 'quota_sha' in inp:assert len(covered)==rec['mul']
                    else:assert len(covered)<=rec['mul'] and (status is not True or len(covered)>0)
                    for i in covered:
                        assert flags[i] in ('untested',label);flags[i]=label
            for w in positives:
                if sorted(w['axes'][:6])!=ds:continue
                g={tuple(e) for e in w['edges']}
                holes=sum(1<<x for x in range(64) if (x,x+64) not in g)
                d,h=ordered({'holes':str(holes),'degrees':w['axes'][:6]});assert list(d)==ds
                cases=[i for z in sorted_orbit(h,ds) for i in equiv.get(z,[])]
                assert cases and all(flags[i]!='unsat' for i in cases)
                for i in cases:flags[i]='sat'
            splits={label:sorted(i for i in ids if flags[i]==label) for label in ('sat','unsat','unknown','untested')}
            state=('real_near_facet' if splits['sat'] else
                   'excluded' if len(splits['unsat'])==len(ids) else 'open_in_this_audit')
            frequencies[state]+=1
            out.append(dict(near=ds,far=sorted(85-k for k in ds),index=idx,geometric_rows=r['counts'][idx],quota_rows=len(ids),
                            status=state,remaining_ids={k:v for k,v in splits.items() if k!='unsat'},excluded_rows=len(splits['unsat'])))
    assert len(out)==21
    result=dict(sources=sources,status_counts=dict(frequencies),spectra=out)
    dst=D/'frontier.json.gz'
    if args.record:dst.write_bytes(gzip.compress(json.dumps(dict(checked=result,cpu_s=round(time.process_time()-t,3)),separators=(',',':')).encode(),mtime=0))
    else:assert read(dst)['checked']==result
    print(frequencies,sum(r['quota_rows'] for r in out),sum(r['excluded_rows'] for r in out),round(time.process_time()-t,3))
if __name__=='__main__':main()
