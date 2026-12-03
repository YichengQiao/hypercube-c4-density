"""Rebuild the coverage computation and independent per-pattern wedge bounds."""
from pathlib import Path
import os,json,gzip,subprocess,time,resource,tempfile
import geometry,classes
here=Path(__file__).resolve().parent
def check(t):
    geometry.build(t)
    tab=geometry.pilot(t)
    assert tab==json.load(gzip.open('pilot.json.gz'))
    classes.compute()
    words=json.load(open('words.json'))
    prices=json.load(open('checks.json'))
    subprocess.run(['g++','-std=c++20','-O3','-mpopcnt',here/'worker.cpp','-o',t/'price'],check=True)
    seen=nodes=0
    for word, (cfg,expected) in zip(words,prices,strict=True):
        w,style,change,shift=cfg
        def turn(e):
            x=e//8
            return 8*(((x<<shift)|(x>>(8-shift)))&255)+(e%8+shift)%8
        assert 0<=shift<=7 and len(set(word))==len(word)==19
        stream='19 '+' '.join(str(turn(e))for e in word)+' 0\n'
        raw=subprocess.check_output([t/'price',str(220000000),str(w),str(style)],input=stream,
                       text=True,env={**os.environ,'TWEAK':str(change)},timeout=22)
        row=list(map(int,raw.split()))
        assert row==expected and row[-2:]==[0,1] and row[-4]<220000000
        nodes+=row[-4];seen+=1
    print('classes',seen,'nodes',nodes)
if __name__=='__main__':
    import sys
    if not __debug__ or sys.argv[1:]:raise ValueError('run without arguments')
    start=time.monotonic()
    os.chdir(here)
    with tempfile.TemporaryDirectory() as tmp: check(Path(tmp))
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('CPU_s',round(time.process_time()+sum(u[:2]),3),'elapsed_s',round(time.monotonic()-start,3),'peak_child_KiB',u.ru_maxrss)
