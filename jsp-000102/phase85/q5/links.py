from ledger import *
import local
def compile(d):local.build(d,'links')

def run(d,gap):
 cap,L,book,eligible=build(d)
 rows=[(*x,*y,cap(x,y))for x in sorted(L[0][0])for y in book if sorted(y[:4])==list(y[:4])]
 with (d/f'l{gap}').open('wb')as f:
    sp.run([d/'links',str(gap)],input=''.join(' '.join(map(str,r))+'\n' for r in rows).encode(),stdout=f,check=True)
if __name__=='__main__':
 d=Path(sys.argv[1])
 if sys.argv[2]=='prep':compile(d)
 else:run(d,int(sys.argv[2]))
