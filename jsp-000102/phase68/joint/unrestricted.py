"""Independent unrestricted Q7-53-column check, without any proposed opposite seven-cube."""
from pathlib import Path
from itertools import combinations_with_replacement
import argparse, gzip, hashlib, json, resource, subprocess, tempfile, time
D=Path(__file__).resolve().parent;J=D.parents[1]

def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    t=time.process_time()
    # Sorting deficits gives every nonnegative sorted sextuple capped at 43 with sum 246.
    all_degrees=sorted([sorted(43-x for x in deficits) for deficits in combinations_with_replacement(range(13),6) if sum(deficits)==12])
    rows=[v for v in all_degrees if sum(v[-4:])<=166]
    assert (len(all_degrees),len(rows))==(58,9)
    # This Q6 check applies to a five-address-dimensional piece of the *same* Q7:
    # its vertical count is 32-k. No hypothesis relates it to a far facet.
    q6={}
    for n in (131,132):
        path=J/f'phase64/census/atlas{n}.json.gz'
        data=json.loads(gzip.decompress(path.read_bytes()))['graphs']
        each=[(sum(w.bit_count() for w in line[:6]),max(w.bit_count() for w in line[:6])) for line in data]
        assert all(e==n and z<=25 for e,z in each)
        q6[n]=[len(data),max(z for _,z in each),hashlib.sha256(path.read_bytes()).hexdigest()]
    words=json.loads((D/'physical.json').read_bytes())
    assert all(sum(row['degrees'])==246 for row in words)
    caps=J/'phase63/transfer/caps.txt'
    lines=[caps.read_text().strip(),str(len(rows)),*(' '.join(map(str,a)) for a in rows),str(len(words))]
    for w in words:
        lines.append(' '.join(map(str,(rows.index(sorted(w['degrees'])),int(w['holes']),*w['degrees']))))
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'check'
        subprocess.run(['g++','-std=c++20','-O3',str(D/'blind.cpp'),'-o',str(exe)],check=True)
        raw=subprocess.check_output([exe],input='\n'.join(lines)+'\n',text=True)
    counts=[list(map(int,l.split())) for l in raw.splitlines()]
    assert len(counts)==len(rows) and all(x==y for n,x,y in counts) and sum(x for n,x,y in counts)==17184
    upper=dict(sorted_sextuples=58,excluded_by_four=49,Q6_near_slices=q6,
               matching=[dict(near_vector=row,started=n,surviving_labelled=x,expanded_from_packet=y) for row,(n,x,y) in zip(rows,counts)],
               chart_count=len(words),word_count=len({d['holes'] for d in words}),
               capacity_sha256=hashlib.sha256(caps.read_bytes()).hexdigest(),
               packet_sha256=hashlib.sha256((D/'physical.json').read_bytes()).hexdigest())
    ch=resource.getrusage(resource.RUSAGE_CHILDREN);cpu=round(time.process_time()-t+ch.ru_utime+ch.ru_stime,3)
    upper=json.loads(json.dumps(upper));dest=D/'unrestricted.json'
    if args.record:dest.write_text(json.dumps(dict(checked=upper,cpu_seconds=cpu),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==upper
    print(len(rows),sum(n for n,x,y in counts),sum(x for n,x,y in counts),len(words),cpu)
if __name__=='__main__':main()

