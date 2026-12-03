"""Cold C and full signed-formula Lean replay of both non-saturated root-17 boards."""
from board import *
sys.path.insert(0,str(D.parents[1]/'phase63/shore'))
import run as cert

def proof(root,lean,record):
    st=cost();wt=0;rs=data(root);dd,words=opts(root,rs)
    cases=json.loads((D/f'slack{root}.json').read_bytes())['checked']['remaining']
    out=[];met=[]
    with tempfile.TemporaryDirectory(prefix='q8-aff65-final-') as t:
        wd=Path(t);sign=cert.checker(wd)
        for j,hs,n,g,y,no in cases:
            assert rs[j][:3]==[hs,n,g] and [y,no]==rs[j][3:]
            nv,cs=formulate(root,rs[j],dd,words)
            raw=(f'p cnf {nv} {len(cs)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in cs)).encode()
            prev=json.loads((D/f'pilot-{root}-{j}-1.json').read_bytes())[0]
            sha=lambda b:sha256(b).hexdigest()
            assert prev[:5]==[j,hs,nv,len(cs),sha(raw)] and prev[6] is False
            z=(D/f'r{root}-{j:03}.drat.gz').read_bytes();(wd/'formula').write_bytes(raw);(wd/'proof').write_bytes(gzip.decompress(z))
            cert.verified(wd);cert.verified(wd,'-L','trace.lrat')
            lr=(wd/'trace.lrat').read_bytes()
            for nm,b in cert.compact(raw,lr).items():(wd/nm).write_bytes(b)
            name=f'Root{root}Board{j}';f=wd/(name+'.lean')
            f.write_text((cert.UP/'ProofRow.lean').read_text().replace('Shore61.ProofRow','Affine65.'+name))
            o=cert.compiler(lean,f);assert f'Affine65.{name}.full_unsat' in o['output'] and 'sorryAx' not in o['output']
            if lean.endswith('.exe'):wt+=o['cpu_s']
            out.append([j,hs,n,sha(raw),len(z),sha(z),sha(lr),o.pop('output')]);met.append(o)
    v=dict(rows=out,c_checker_sha256=sign,lean_version=sp.check_output([lean,'--version'],text=True).strip())
    costs=dict(cpu_s=round(cost()-st+wt,4),peak_KiB=max(cert.rss(),*(x['peak_KiB'] for x in met)),lean=met)
    p=D/f'proof{root}.json'
    if record:p.write_text(json.dumps(dict(checked=v,cost=costs),indent=1)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==v
    print('full signed formulas',len(out),costs,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--root',type=int,default=17);p.add_argument('--record',action='store_true')
    a=p.parse_args();proof(a.root,str(Path(a.lean).resolve()),a.record)
