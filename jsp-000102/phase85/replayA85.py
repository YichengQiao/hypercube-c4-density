"""Cold repeated native decisions for profile A."""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
cmds=['q5/verify.py --full','q5/finish.py','q5/other.py','q5/control.py','q5/neighbors.py']
if __name__=='__main__':
    if not __debug__:raise ValueError
    data=[]
    for cmd in cmds:
        data.append(execute(('repeat',*cmd.split()),D,None))
        if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data,indent=2)+'\n')
