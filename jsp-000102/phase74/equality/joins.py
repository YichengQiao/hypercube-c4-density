"""Exact joining choices, maximal covers and mandatory common sites of each pair."""
from pairs import *
def buildjoins():
    d=J/'phase73/min37'
    logic=(d/'independent.cpp').read_text()
    logic=logic[logic.index('int link[32],match[32];'):logic.index('   assert(n==27);fits++;')]
    extra=(d/'extra.hpp').read_text()
    extra=extra[extra.index('    memset(match'):]
    extra=extra.replace('if(n==27){','if(n==26){').replace('==37','==38').replace('==36','==37')
    extra=extra.replace('exact36++;','exact.push_back(Z);').replace('sels++;actual.emplace(a,canonical(aut,b,Z));','maximal.push_back(Z);')
    handoff=r"""
using W=uint64_t;
int val(int x,int left){return x|(((popcount((unsigned)x)&1)^(!left))<<5);}
vector<W>exact,maximal;
void check(A x,const A& y,int rank){
"""
    body=source().split('int main(int argc')[0]
    return body+handoff+logic+'\nassert(n==rank);\n'+extra+'\n}\n'+(D/'joins.cpp').read_text()
def stamp(p):
    with p.open('rb')as f:return [p.stat().st_size,hashlib.file_digest(f,'sha256').hexdigest()]
def run(o):
    t=cpu();wall=time.monotonic()
    dat=seeds()
    lock=read(D/('pairs0-%s.json'%o.end))['checked']
    assert stamp(o.pairs)[1]==lock['stream_sha'] and sha(dat)==lock['seed_sha']
    with tempfile.TemporaryDirectory()as td:
        root=o.prefix or Path(td)/'cover'
        exe=Path(td)/'a';compile(buildjoins(),exe)
        p=subprocess.run([exe,o.pairs,root],input=dat,capture_output=True,timeout=70,check=True)
        files={k:stamp(Path(str(root)+'-'+k))for k in ['exact','max','core']}
    stats=[list(map(int,s.split()))for s in p.stdout.splitlines()]
    for a,b in zip(stats,lock['by_quota'],strict=True):
        assert a[:7]==b[:7] and b[7]==0 and sum(a[10:])==sum(a[5:7])
    checked=dict(by_quota=stats,totals=list(map(sum,zip(*stats)))[5:],files=files)
    info=dict(checked=checked,cpu_s=cpu()-t,wall_s=time.monotonic()-wall,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=D/f'joins0-{o.end}.json'
    if o.record:f.write_text(json.dumps(info,indent=1)+'\n')
    assert read(f)['checked']==checked
    print(checked['totals'],files,info['cpu_s'],info['peak_kib'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('pairs',type=Path);p.add_argument('--prefix',type=Path)
    p.add_argument('--end',type=int,default=421);p.add_argument('--record',action='store_true')
    run(p.parse_args())
