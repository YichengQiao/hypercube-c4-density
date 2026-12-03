"""Full optional build. For the sharp theorem alone use standalone.py."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase75'))
import clean75 as prev
from prev76 import MAIN
EXTRA=['Original76']
if __name__=='__main__':
    prev.EXTRA+=['../phase76/'+s for s in MAIN+EXTRA]
    parser=prev.argparse.ArgumentParser()
    parser.add_argument('directory',type=Path)
    parser.add_argument('--receipt',required=True,type=Path)
    parser.add_argument('--lean',default='lean')
    o=parser.parse_args();o.full=True
    prev.run(o)
