"""Canonical trits in the two balanced charts. Keep one reference coloring per trit."""
from rep import *
sys.path.insert(0,str(C))
import final
import argparse
tone=final.tone
def subword(w,v):
    both=(v>>1)&tone
    single=v&tone
    left=single&w
    return 3*both+left+2*(single^left)
def words(which):
    gs,_,tab=final.assembled()
    for i in (3110,3517):
        h,v=gs[i];allw=[]
        for d,quota in enumerate(v):
            parents=[int(w,16) for w in tab[i,d]]
            exact,dom=final.expand(parents,quota)
            if which=='exact':
                pick={final.ternary(w):w for w in parents}
                allw.extend(pick[k]for k in sorted(exact))
            else:
                pick={}
                for w in parents:
                    if w.bit_count()==246:continue
                    _,subset=final.expand([w],quota)
                    for k in subset:
                        if k in pick:continue
                        u=subword(w,k)
                        assert final.ternary(u)==k and (u&w)==u
                        pick[k]=u
                assert pick.keys()==dom
                allw.extend(pick[k]for k in sorted(dom))
        yield h,allw
def run(mode):
    t=cpu()
    out=[]
    for h,w in words(mode):
        result=rows({h:w})
        assert sum(v[2]for v in result)==len(w)
        print(h,len(w),len(result),sum(1 for row in result if row[-1]>1),round(cpu()-t,3),flush=True)
        for row in result:out.append([*row,hex(w[row[1]])])
    f=D/(mode+'.json.gz')
    if f.exists():assert json.loads(gzip.decompress(f.read_bytes()))==out
    else:f.write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('kind',choices=['dom','exact'])
    run(p.parse_args().kind)
