"""One fresh Lean source directory for the 26 main modules and Even72."""
from replay import *
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean',type=Path,required=True)
    opt=ap.parse_args()
    check()
    exe=opt.lean.resolve()
    win=str(exe).endswith('.exe')
    path=lambda p:subprocess.check_output(['wslpath','-w',str(p)],text=True).strip() if win else str(p)
    folder=None
    if win:
        t=subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip()
        folder=subprocess.check_output(['wslpath','-u',t],text=True).strip()
    with tempfile.TemporaryDirectory(dir=folder)as temp:
        wd=Path(temp)/'src'
        subprocess.run([sys.executable,'-B',D/'full.py',wd],check=True)
        for m in ['build.py','even.py']:
            subprocess.run(['python.exe' if win else sys.executable,'-B',path(D/m),path(wd),'--lean',path(exe)],check=True)
if __name__=='__main__':main()
