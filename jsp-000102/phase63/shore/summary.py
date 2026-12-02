"""Reconcile every committed shard with its row, physical, C and Lean receipts."""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
from zipfile import ZipFile
import gzip

HERE=Path(__file__).resolve().parent
def digest(b):return hashlib.sha256(b).hexdigest()
def collect(partial=False):
    cat=json.loads((HERE/'catalogue.json').read_bytes())
    groups=[(0,3)]+[(a,min(484,a+24)) for a in range(3,484,24)]
    stats=Counter();stages=Counter();peak=0
    c_counts=Counter()
    ids={'UNSAT':[],'LOCAL_SAT':[],'UNKNOWN':[]};old=set(cat['old_rows'])
    shas={}; sizes={}; lean_signed=set()
    for a,b in groups:
        stem=f"part-{a:03d}-{b-1:03d}"
        path=HERE/(stem+".json")
        if partial and not path.exists():continue
        d=json.loads(path.read_bytes());archive=HERE/(stem+'.zip')
        assert [r['row'] for r in d['rows']]==list(range(a,b))
        assert digest(archive.read_bytes())==d['archive_sha256']
        size=archive.stat().st_size;assert size<8_000_000 and size==d['bytes']
        sizes[archive.name]=size;shas[archive.name]=d['archive_sha256']
        stages['discover']+=d['metrics']['cpu_s'];peak=max(peak,d['metrics']['peak_KiB'])
        with ZipFile(archive) as z:
            for r in d['rows']:
                i=r['row'];ids[r['status']].append(i)
                if r['status']=='UNSAT':
                    proof=gzip.decompress(z.read(f"{i}.drat.gz"))
                    assert digest(proof)==r['proof_sha256'] and len(proof)==r['proof_bytes']
                    stats['trimmed_bytes']+=len(proof)
                    stats['max_conflicts']=max(stats['max_conflicts'],r['conflicts'])
                    stats['conflicts']+=r['conflicts'];stats['original_bytes']+=r['raw_bytes']
                assert (i in old)==(r['route'][0]=='older_split')
        cr=HERE/(stem+'-cold.json')
        if cr.exists():
            c=json.loads(cr.read_bytes());assert c['archive_sha256']==d['archive_sha256'] and c['rows']==list(range(a,b))
            c_counts['checked']+=len(c['rows']);stages['cold_C']+=c['metrics']['cpu_s'];peak=max(peak,c['metrics']['peak_KiB'])
        else:assert partial
        lr=HERE/(stem+'-lean.json')
        if lr.exists():
            ll=json.loads(lr.read_bytes())
            assert [k['row'] for k in ll['rows']]==list(range(a,b))
            for r,t in zip(d['rows'],ll['rows']):
                if r['status']!='UNSAT':continue
                assert t['cnf_sha256']==r['cnf_sha256'] and t['drat_sha256']==r['proof_sha256']
                assert len(t['lrat_sha256'])==64 and set(t['packed'])=={'core.txt','core.ids','dense.lrat','full.txt'}
                assert f"'Shore63.D3Row{r['row']:04d}.full_unsat'" in t['output'] and 'Lean.ofReduceBool' in t['output']
                lean_signed.add(r['row']);stats['lean_process_wall_total']+=t['wall_s'];stats['lean_process_cpu_total']+=t['cpu_s']
                stats['total_full_lrat_bytes']+=t['lrat_bytes']
            stages['full_Lean_pipeline']+=ll['metrics']['cpu_s'];peak=max(peak,ll['metrics']['peak_KiB'])
        else:assert partial
    if not partial:
        assert sorted(sum(ids.values(),[]))==list(range(484))
        assert c_counts['checked']==484 and set(ids['UNSAT'])==lean_signed
    return dict(rows={k:len(v) for k,v in ids.items()},
        new_unsat=sum(i not in old for i in ids['UNSAT']),old_unsat=sum(i in old for i in ids['UNSAT']),
        lean_signed=len(lean_signed),cold_C_inputs=c_counts['checked'],unresolved={k:v for k,v in ids.items() if k!='UNSAT'},
        shards=shas,sizes=sizes,total_archive_bytes=sum(sizes.values()),peak_process_KiB=peak,
        cpu_seconds={k:round(v,4) for k,v in stages.items()},proof_stats={k:round(v,5) for k,v in stats.items()})
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--partial',action='store_true');p.add_argument('--record',action='store_true');a=p.parse_args()
    result=collect(a.partial);out=HERE/'result.json'
    if a.record:
        assert not a.partial
        out.write_text(json.dumps(result,indent=2)+'\n')
    elif not a.partial:assert result==json.loads(out.read_bytes())
    print({k:result[k] for k in ['rows','new_unsat','old_unsat','lean_signed','cold_C_inputs','total_archive_bytes','cpu_seconds','peak_process_KiB']})

