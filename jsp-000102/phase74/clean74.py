"""Cold build, first the 135 pinned imports and controls, then the new theorems."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase73'))
import clean73,last73
NAMES=['Move74','Shift74','Three74','Two74','LeanParity74','Block74','General74']
if __name__=='__main__':
    clean73.NAMES+=last73.EXTRA+['../phase74/'+n for n in NAMES]
    clean73.main()
