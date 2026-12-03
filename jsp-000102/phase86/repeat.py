"""Cold repeated native decisions for profile A."""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
cmds=['batch/run.py 0 6','pair/maximize.py','pair/control.py']
if __name__=='__main__':
    if not __debug__:raise ValueError
    data=[]
    for cmd in cmds:
        data.append(execute(('repeat',*cmd.split()),D,None))
        if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data,indent=2)+'\n')
