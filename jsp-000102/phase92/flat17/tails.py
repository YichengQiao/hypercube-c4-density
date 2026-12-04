from classes import *
def tail(t,frm,c):
    st=cpu();ids=json.load(pr.gzip.open(t/f'h{frm}.gz'))['checked'][-1];w=words(t)
    x=pr.run(t,w,ids,c)
    pr.store(t/f'h{frm+1}.gz',dict(checked=x,cpu=cpu()-st))
    print(len(x[-1]),Counter('width'if not r else 'leaf' if r[-2] else 'cap'if not r[-1] else 'pass' for _,r in x[1]),cpu()-st,flush=True)
if __name__=='__main__':tail(Path(sys.argv[1]),int(sys.argv[2]),list(map(int,sys.argv[3:])))
