"""All 246-edge first sides extensible to at least 247. Try a relaxed upper bound."""
import run, itertools
from run import argparse,Path
near,iso,make=run.near,run.isolated,run.make
def cases(mode):
    if mode=='one':
        return [(h,s)for h,_,s in iso()for _ in range(6)]
    if mode=='two':
        return [(h,s)for h,_,s in near()for _ in range(21)]
    raise ValueError(mode)
def source(mode):
    s=make('parent').replace('readBank(131)','readBank(132)')
    if mode=='two':
        dirs=list(itertools.combinations_with_replacement(range(6),2))
        inc='int dirs[21][2]={'+','.join('{'+str(i)+','+str(j)+'}'for i,j in dirs)+'};for(int d:dirs[id%21])req[d]++;'
        s=s.replace('req[id%6]++;',inc).replace('44-','45-').replace('.n-84','.n-83').replace('.n<84','.n<83').replace('n==84','n==83')
    return s
def main():
    run.cases=cases
    run.make=source
    prev=run.charts
    run.charts=lambda _:prev(132)
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['one','two'])
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int)
    p.add_argument('--time',type=int)
    p.add_argument('--output',type=Path)
    p.add_argument('--ptx',type=Path)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    run.main(p.parse_args())
if __name__=='__main__':main()
