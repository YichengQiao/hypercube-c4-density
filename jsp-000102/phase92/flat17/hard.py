from classes import *
def do(t):
    st=cpu();w=key(t)
    ids=list(w)
    for cfg in [[130000,19,1,4],[1500000,22,1,304]]:
        x=pr.run(t,w,ids,cfg)
        f=t/f'h{cfg[1]}.gz';pr.store(f,dict(checked=x,cpu=cpu()-st));ids=x[-1]
        print(len(ids),Counter('width'if not r else 'leaf' if r[-2] else 'cap'if not r[-1] else 'pass' for _,r in x[1]),cpu()-st,flush=True)
if __name__=='__main__':do(Path(sys.argv[1]))
