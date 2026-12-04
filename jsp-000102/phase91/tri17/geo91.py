from pathlib import Path
D=Path(__file__).resolve().parent
S=D.parents[1]/'phase85/triple17'
src=(S/'geo.py').read_text().replace("D.parent/'three","S.parent/'three")
src=src.replace('cc(t,\'ext\',s+extra)',"cc(t,'ext',s.replace('57','59').replace('114','118')+extra.replace('54','56'))")
src=src.replace('0,55,2','0,57,2').replace('54-a','56-a')
exec(src[:src.index("if __name__")])
k=(S/'key.py').read_text().replace('def run','def reroot').replace("replace('55','57').replace('65735','65535')","replace('55>','59>').replace('==55)','==59)')")
exec(k[k.index('def reroot'):k.index("if __name__")])
if __name__=='__main__':
    assert __debug__
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True)
    run(t);reroot(t)
