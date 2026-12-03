from pathlib import Path
import sys
D=Path(__file__).resolve().parent; J=D.parents[1]
sys.path.insert(0,str(J/'phase68/cuts/isolated'))
from universal import labels,FULL,DUP
def data():
 return [tuple((s>>(16*i))&65535 for s in (w,FULL^DUP^w) for i in range(5))for w in sorted(labels())]
if __name__=='__main__':
    rows=data()
    print(len(rows))
    for row in rows:print(*row)
