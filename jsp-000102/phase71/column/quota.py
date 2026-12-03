from scan import *
def quota_input(N):
    packetfile=D/f'rows-{N}.json.gz'
    packet=[row for group in read(packetfile)['checked']['groups'].values() for row in group['rows']]
    inp=[(J/'phase63/transfer/caps.txt').read_text().strip()]
    for n in (131,132):
        book=read(J/f'phase64/census/atlas{n}.json.gz')
        variants=set()
        for row in book['graphs']:
            e=[w.bit_count() for w in row[:6]]
            for i,v in enumerate(e):
                if v>=24:variants.add((0xffffffff^row[i],*(e[:i]+e[i+1:])))
        inp.append(str(len(variants)));inp.extend(' '.join(map(str,r))for r in sorted(variants))
    inp.append(str(len(packet)))
    inp.extend(' '.join(map(str,(int(h,16),*e))) for h,*e in packet)
    return packet,'\n'.join(inp)+'\n',sha(packetfile.read_bytes())
def main():
    p=argparse.ArgumentParser();p.add_argument('N',type=int);p.add_argument('--record',action='store_true')
    a=p.parse_args();t=cpu()
    packet,inp,digest=quota_input(a.N)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'split';subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'quota.cpp','-o',exe],check=True)
        job=subprocess.run([exe],input=inp,text=True,check=True,capture_output=True)
    ids=list(map(int,job.stdout.split()));assert ids==sorted(set(ids))
    data=dict(input_sha=digest,domain=list(map(int,job.stderr.split())),ids=ids)
    out=dict(checked=data,cpu_s=round(cpu()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=D/f'quota-{a.N}.json.gz'
    if a.record:f.write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
    else:assert read(f)['checked']==data
    print(a.N,len(packet),len(ids),out['cpu_s'])
if __name__=='__main__':main()

