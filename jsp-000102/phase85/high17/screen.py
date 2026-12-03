from coverage import *
import wedge
env=dict(vars(wedge))
exec(inspect.getsource(wedge.build).replace('n==19||n==21','n==17||n==19||n==21'),env)
exec(inspect.getsource(wedge.runprice).replace('(19,21)','(17,19,21)'),env)
exec(inspect.getsource(wedge.discover).replace('64','256'),env)
build=env['build'];runprice=env['runprice'];discover=env['discover']
if __name__=='__main__':
    t=Path('/tmp/high85');W=json.load(gzip.open(HERE/'geometry.json.gz'))['words']
    if not (t/'price').exists():build(t)
    discover(t,W,list(map(int,sys.argv[1:])))
