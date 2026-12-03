"""Expose the complete excluded-outside-list formulas, including projection blocks."""
from batches import D,J,cases,instance,sha
from coordinates import read
import subprocess,sys
sys.path.insert(0,str(J/'phase61/shore'))
from compact import compact

def inputs():
    cases42=cases(42)
    assert len(cases42)==1404
    for batch in range(12):
        data=read(f'b{batch}.json.gz')['checked']
        for (i,_,h,q),(j,words,seals) in zip(cases42[batch::12],data,strict=True):
            assert i==j
            raw,proof=instance(h,q,words)
            assert seals==[sha(raw),sha(proof),len(proof)]
            yield i,h,q,raw,proof

def generate(w,t):
    packets=[]
    modules=[]
    for ix,(i,h,q,raw,proof) in enumerate(inputs()):
        (t/'f').write_bytes(raw)
        (t/'p').write_bytes(proof)
        cp=subprocess.run([t/'c','f','p','-L','lrat'],cwd=t,capture_output=True,check=True)
        assert b's VERIFIED' in cp.stdout
        out=compact(raw,(t/'lrat').read_bytes())
        for name,value in out.items():
            (w/f'end{ix}-{name}').write_bytes(value)
        text=' '.join(f'(include_str "end{ix}-{name}")'for name in ('full.txt','core.txt','core.ids','dense.lrat'))
        packets.append(f'packet {i} {h} {q} '+text)
        if len(packets)==16 or ix+1==1404:
            mod='EndBatch71_'+str(len(modules))
            src='import Check68\nnamespace '+mod+'\nopen Holes68\ndef boards : List Board := [\n'
            src+=',\n'.join(packets)+']\ntheorem valid : boards.all checked = true := by native_decide\n'
            (w/(mod+'.lean')).write_text(src+'end '+mod+'\n')
            packets.clear()
            modules.append(mod)
    assert ix==1403
    return modules
