from geometry import *
import roll
def run(t,aa,limit=0):
    st=geo.cpu();roll.HERE=ROOT
    for a in aa:
        if limit and geo.cpu()-st>=limit:break
        roll.roll(t,a,limit-geo.cpu()+st if limit else 0)
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve()
    start,stop=map(int,sys.argv[2:4]);limit=int(sys.argv[4])
    run(t,range(start,stop+1,2),limit)
