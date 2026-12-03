"""All six prism cuts, with correctly oriented five-column projections of the high-Q6 atlas."""
import argparse,collections,gzip,json,subprocess,tempfile
from pathlib import Path
from scan import D,J,cpu,sha
def main():
    parser=argparse.ArgumentParser();parser.add_argument('minimum',type=int);parser.add_argument('--record',action='store_true');args=parser.parse_args()
    start=cpu()
    S=D/f'rows-{args.minimum}.json.gz'
    old=json.loads(gzip.decompress(S.read_bytes()))['checked']
    packet=old['rows'];inp=[(J/'phase63/transfer/caps.txt').read_text().strip()]
    for n in (131,132):
        book=json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
        variants=set()
        for row in book:
            e=[w.bit_count() for w in row[:6]]
            for i,v in enumerate(e):
                if v>=24:variants.add((0xffffffff^row[i],*(e[:i]+e[i+1:])))
        inp.append(str(len(variants)));inp.extend(' '.join(map(str,r)) for r in sorted(variants))
    inp.append(str(len(packet)));inp.extend(' '.join(map(str,(int(h,16),*e))) for _,h,*e in packet)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'split';subprocess.run(['g++','-O3','-std=c++20','-mbmi2',D/'quota.cpp','-o',exe],check=True)
        job=subprocess.run([exe],input='\n'.join(inp)+'\n',text=True,check=True,capture_output=True)
    ids=list(map(int,job.stdout.split()));assert ids==sorted(set(ids))
    stats=collections.Counter(packet[i][0] for i in ids)
    data=dict(input_sha=sha(S.read_bytes()),domain=list(map(int,job.stderr.split())),sizes=[stats[i] for i in range(len(old['counts']))],ids=ids)
    cpu_s=round(cpu()-start,3);out=D/f'quota-{args.minimum}.json.gz'
    if args.record:out.write_bytes(gzip.compress(json.dumps(dict(checked=data,cpu_s=cpu_s),separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(out.read_bytes()))['checked']==data
    print(args.minimum,len(packet),len(ids),data['sizes'],data['domain'],cpu_s)
if __name__=='__main__':main()
