"""Check grouped cores against all raw inputs by pulling back physical edges."""
from align import *
def run(rec):
    t=cpu();prefix,src,tag=sys.argv[1:4]
    inputs=[Path(prefix+k)for k in modes]
    sets=[Path(src),Path(src+'-map')]
    ck=read(D/(tag+'.json'))['checked']
    assert [stamp(p)for p in sets]==[ck['cores'],ck['link']]
    for p,m in zip(inputs,modes):assert stamp(p)==read(D/f'children{m}.json')['checked']['stamp']
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';compile((D/'verify.cpp').read_text(),exe)
        checked=list(map(int,subprocess.check_output([exe,*sets,*inputs],timeout=80).split()))
    assert checked[:2]==ck['totals'][1:3]
    v=dict(checked=checked,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    lock=D/('verify-'+tag+'.json')
    if rec:lock.write_text(json.dumps(v,indent=1)+'\n')
    assert read(lock)['checked']==checked
    print(v)
if __name__=='__main__':run('--record'in sys.argv)
