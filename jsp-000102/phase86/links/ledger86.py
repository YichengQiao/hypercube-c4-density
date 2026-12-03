"""Check source and array attribution without recomputing branch decisions."""
from links import *
import full,second,path
def main(d):
 if '--summary'not in sys.argv:sys.argv.append('--summary')
 full.main(d)
 second.main(d)
 assert not any(path.main(d,49,75000000,0,True).values())
 assert not any(path.main(d,4,75000000,0,True).values())
 ids={21,22,35,36,27,28,41,42,49,50,67,68,4,5,15,16}
 keep=set(range(77))-ids-{51,52,69,70}
 S=[set(map(int,r.split()[1:]))for i,r in enumerate(gzip.open(old.D/'remaining.txt.gz'))if i in keep]
 F=old.neighbors.graph()
 result=[len({F[i]%(2**384)for i in keep}),len(keep),sum(map(len,S)),len(set.union(*S))]
 assert result==[29,57,632883,19077]
 print('remaining ordinary pairs / far classes / class-array pairs / distinct arrays:',result)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
