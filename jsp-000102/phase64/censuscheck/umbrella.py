"""Regenerate the case modules from archived signatures and compile the aggregate theorem."""
from terminal_lean import *
import os,shutil

def aggregate(lean,record):
    st=cpu();base=json.loads((D/'terminal_lean.json').read_bytes())['checked'];cases=base['rows']
    assert len(cases)==39
    g=json.loads((P/'facet302.json').read_bytes())['classes']
    front={(i,h):(int(y,16),int(n,16)) for i,h,y,n in json.loads(gzip.decompress((P/'sharp302-open.json.gz').read_bytes()))}
    keep={(r['root'],int(r['holes'],16)) for r in cases}
    tight={(i,h):ts for i,h,ts in encoder.boards(True) if (i,h) in keep}
    slots,_=encoder.readslots();mp={i:encoder.layout(g[i]) for i,_ in keep}
    with tempfile.TemporaryDirectory(prefix='rebuild-facet-aggregate-') as td:
        wd=Path(td);tree=wd/'qualified';tree.mkdir()
        checker=certificates.checker(wd);assert checker==base['checker_sha256']
        for file in ['Dense64.lean','facet-words.txt']:shutil.copy(P/file,tree/file)
        shutil.copy(D/'Aperiodic64.lean',tree/'Aperiodic64.lean')
        for idx,row in enumerate(cases):
            i,h=row['root'],int(row['holes'],16);assert idx==row['index']
            n,cls=encoder.formula(i,h,g[i],front[i,h],tight[i,h],slots,mp[i])
            raw=(f'p cnf {n} {len(cls)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in cls)).encode()
            proof=(P/'terminal'/f'{idx:03}.drat.gz').read_bytes()
            sha=lambda b:sha256(b).hexdigest()
            assert sha(raw)==row['cnf_sha256'] and sha(proof)==row['drat_gzip_sha256']
            (wd/'formula').write_bytes(raw);(wd/'proof').write_bytes(gzip.decompress(proof))
            certificates.verified(wd,'-L','trace.lrat')
            lr=(wd/'trace.lrat').read_bytes();assert sha(lr)==row['lrat_sha256']
            name=f'Case{idx:02}';(tree/name).mkdir()
            leantext=(certificates.UP/'ProofRow.lean').read_text().replace('Shore61.ProofRow','Facet302_64.'+name)
            for k,v in certificates.compact(raw,lr).items():
                (tree/name/k).write_bytes(v);leantext=leantext.replace(f'include_str "{k}"',f'include_str "{name}/{k}"')
            (tree/(name+'.lean')).write_text(leantext)
        if lean.lower().endswith('.exe'):
            cmds=['python.exe','-B',certificates.pathwin(D/'compile_umbrella.py'),certificates.pathwin(tree),certificates.pathwin(lean)]
        else:cmds=[sys.executable,'-B',str(D/'compile_umbrella.py'),str(tree),lean]
        data=json.loads(sp.check_output(cmds,text=True));assert len(data)==41
    for idx,row in enumerate(data[:39]):
        assert row['axioms']==cases[idx]['axioms']
    headline=data[-1]['axioms'];assert 'Facet302_64.aperiodic_of_coverage' in headline and 'sorryAx' not in headline
    sig=dict(module_count=41,complete_formulas=39,axioms=headline,lean_version=base['lean_version'],
        umbrella_sha256=sha256((D/'Aperiodic64.lean').read_bytes()).hexdigest())
    total=cpu()-st+(sum(z['cpu_s'] for z in data) if lean.lower().endswith('.exe') else 0.)
    met=dict(cpu_s=round(total,4),peak_KiB=max(certificates.rss(),*(z['peak_KiB'] for z in data)),modules=data)
    finish('umbrella',sig,met,record);print(sig,met['cpu_s'],met['peak_KiB'])
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--lean',required=True);a.add_argument('--record',action='store_true')
    p=a.parse_args();aggregate(str(Path(p.lean).resolve()),p.record)
