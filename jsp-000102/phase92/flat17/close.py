from lift import *
def close(t,exe):
    rec,w=json.load(pr.gzip.open(t/'lift.gz'));ids=list(range(len(w)))
    for j,c in enumerate([[58000,19,1,4],[600000,21,1,304],[3500000,23,1,0],[12500000,23,1,207]]):
        if not ids:break
        st=cpu()
        x=pr.run(exe,w,ids,c);print(j,len(x[-1]),cpu()-st,flush=True)
        pr.store(t/f'j{j}.gz',dict(checked=x,cpu=cpu()-st))
        ids=x[-1]
if __name__=='__main__':close(Path(sys.argv[1]),Path(sys.argv[2]))
