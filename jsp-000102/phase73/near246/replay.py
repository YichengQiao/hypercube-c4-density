"""Regenerate the physical census and the two pairing scans using CPU only."""
from scan13 import *
def main():
    t=cpu()
    with tempfile.TemporaryDirectory()as tmp:
        for fn,opt in [
                ('hall',[]),('signatures',['--limit','13000000','--work',tmp]),('screen',[]),
                ('scan13',['--objects',tmp]),('group13',[]),
                ('test13',['m36','--minimum','36']),('test13',['m36b','--minimum','36']),
                ('words',[]),('compare',['--work',tmp])]:
            subprocess.run([sys.executable,'-B',D/(fn+'.py'),*opt],check=True)
    print('seconds CPU',cpu()-t)
if __name__=='__main__':main()
