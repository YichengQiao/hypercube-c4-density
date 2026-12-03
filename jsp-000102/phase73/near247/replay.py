"""Cold min-36 front end. --full runs both extension scans on every maximal join."""
from survey import *
def go(o):
    if not __debug__:raise RuntimeError('assertions required')
    t=cpu()
    def run(script,*params):subprocess.run([sys.executable,'-B',D/script,*map(str,params)],check=True)
    with tempfile.TemporaryDirectory()as temp:
        w=Path(temp);input=w/'rows';f=w/'primary';g=w/'other-result'
        run('survey.py',36,'--work',w)
        run('six.py');run('export.py',input);run('cover.py',input)
        a=json.loads((D/'full.json').read_text())['checked']
        b=json.loads((D/'other.json').read_text())['checked']
        assert a['input']==b['input']==sha(input.read_bytes()) and a['totals'][-1]==0 and not b['bad']
        if o.full:
            def flags(ptx):
                return (['--ptx',ptx]if ptx else [])+['--time',o.time]+(['--include',o.include]if o.include else [])
            run('bulk.py',w,input,f,'--name','full.json',*flags(o.ptx))
            run('other.py',w,input,g,f,*flags(o.other))
        if o.estimate:
            run('survey.py',37,'--work',w)
            run('estimate.py','--work',w)
    print('CPU seconds',cpu()-t)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ['full','estimate']:p.add_argument('--'+k,action='store_true')
    for k in ['ptx','other','include']:p.add_argument('--'+k)
    p.add_argument('--time',type=int,default=2000)
    go(p.parse_args())


