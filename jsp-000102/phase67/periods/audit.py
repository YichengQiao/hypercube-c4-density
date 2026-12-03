"""Independently reconstruct rank-two heavy masks; count signed light coordinate cuts."""
from pathlib import Path
import argparse, collections, gzip, hashlib, itertools, json, time
D = Path(__file__).resolve().parent
J = D.parents[1]
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--record',action='store_true');args=parser.parse_args()
    start=time.process_time()
    rows_file=J/'phase64/census/remaining.json.gz'
    groups_file=J/'phase63/rank2/count.json'
    old_file=J/'phase66/characters/front.json'
    old={(g,m) for g,m,*_ in json.loads(old_file.read_bytes())['checked']['rows']}
    groups=json.loads(groups_file.read_bytes())['checked']['classes']
    rows=json.loads(gzip.decompress(rows_file.read_bytes()))
    hist=collections.Counter();weight=collections.Counter();bad=[];seen=set()
    for g,s,mul in rows:
        word=int(s,16) if isinstance(s,str) else s
        if (g,word) in old:continue
        assert (g,word) not in seen;seen.add((g,word))
        period=groups[g]['space']
        reps=sorted({min(x^a for a in period) for x in range(128)})
        assert len(reps)==32 and len(set(period))==4
        holes=[x^a for i,x in enumerate(reps) if word>>i&1 for a in period]
        assert len(holes)==len(set(holes))==40
        c=[sum((x>>i)&1 for x in holes) for i in range(7)]
        margin=min(min(n,40-n) for n in c)
        nlab=mul*groups[g]['spaces']
        hist[margin]+=1;weight[margin]+=nlab
        if margin<11:bad.append([g,word,nlab,c])
    assert len(seen)==3034 and sum(weight.values())==446445440
    rows=[[k,hist[k],weight[k]] for k in sorted(hist)]
    data=dict(input_orbits=len(seen),input_labelled=sum(weight.values()),minimum_coordinate_half=rows,
              removed_orbits=len(bad),removed_labelled=sum(row[2] for row in bad),removed=bad,
              input_sha256={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in (rows_file,groups_file,old_file)})
    if args.record:(D/'audit.json').write_text(json.dumps(dict(checked=data,cpu_seconds=round(time.process_time()-start,4)),indent=1)+'\n')
    else:assert json.loads((D/'audit.json').read_bytes())['checked']==data
    print(rows, 'removed',len(bad),data['removed_labelled'], round(time.process_time()-start,3))
if __name__=='__main__':main()

