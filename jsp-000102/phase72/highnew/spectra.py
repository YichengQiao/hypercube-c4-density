from input import *
import tempfile,subprocess,resource,sys,time,argparse
def cpu():
    w=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+w.ru_utime+w.ru_stime
def run(o):
    clock=cpu();F=charts(131);N=list(near());ids=range(o.start,o.stop)
    assert all(sum(g0.bit_count()for g0 in g)==124 for h,q,s in N for g in s)
    rows=[[len(F)],*F]+[[i,N[i][0],*N[i][2][0],*N[i][2][1]]for i in ids]
    with tempfile.TemporaryDirectory()as t:
        exe=t+'/go'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'spectra.cpp','-o',exe],check=True)
        try:
            r=subprocess.run([exe],input='\n'.join(' '.join(map(str,r))for r in rows).encode(),timeout=o.time,check=True,stdout=subprocess.PIPE)
            s=r.stdout
        except subprocess.TimeoutExpired as e:s=e.stdout
        names='pairs_pair pairs_far open id single_tests min_single min_pair spectra pass'.split()
        lines=[dict(zip(names,map(int,row.split()),strict=True))for row in s.decode().splitlines()]
        print(s.decode());assert [r['id']for r in lines]==list(ids)[:len(lines)] and lines
        out=D/f'result-{o.start}-{o.start+len(lines)}.json'
        cost=round(cpu()-clock,3);print('CPU',cost)
        if o.record:out.write_text(json.dumps(dict(checked=lines,cpu_s=cost,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),indent=1)+'\n')
        else:assert len(lines)==len(ids)and json.loads(out.read_bytes())['checked']==lines
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int,default=4);p.add_argument('--time',type=int,default=None)
    p.add_argument('--record',action='store_true');run(p.parse_args())
