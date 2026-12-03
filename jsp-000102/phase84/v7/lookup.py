"""Compare the original and tabulated assignment propagation directly."""
from solve import *
from acc import table
def run(t):
    st=cpu()
    w=(t/'single.txt').read_bytes()
    assert g.sha(w)==json.loads((D/'single.json').read_text())['checked'][1]
    data=b'\n'.join(w.splitlines()[::1024])+b'\n'
    del w
    g.cc(J/'phase83/nested/low.cpp',t/'roles')
    opts=sp.run([t/'roles'],input=data,check=True,capture_output=True)
    w=field.src.replace('defects==53','defects==55')
    def runone(code):
        (t/'control.cpp').write_text(code)
        g.cc(t/'control.cpp',t/'control')
        return sp.check_output([t/'control','1','24'],input=opts.stdout)
    a=runone(w);b=runone(table(w))
    assert a==b and a
    check(D/'lookup.json',[list(map(int,opts.stderr.split())),g.sha(data),g.sha(opts.stdout),g.sha(a)],st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    run(Path(sys.argv[1]).resolve())
