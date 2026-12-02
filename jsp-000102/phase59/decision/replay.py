"""Extract the sealed archive into a fresh directory and run its offline Python+C checks."""
from pathlib import Path
from zipfile import ZipFile
import argparse,hashlib,io,json,resource,subprocess,sys,tempfile,time

H=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x).hexdigest()
def usage():
    ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+ch.ru_stime+ch.ru_utime

def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args()
    st=time.monotonic();cpu=usage();archive=H/'certificates.zip';records=json.loads((H/'discovery.json').read_bytes())
    raw=archive.read_bytes() if archive.exists() else b''.join((H/f'certificate-part-{i}.bin').read_bytes() for i in (1,2))
    assert len(raw)==records['archive_bytes'] and sha(raw)==records['archive_sha256']
    manifest=(H/'manifest.json').read_bytes();m=json.loads(manifest)
    assert sha(manifest)==records['manifest_sha256']
    with tempfile.TemporaryDirectory(prefix='cube59-decision-') as directory,ZipFile(io.BytesIO(raw)) as z:
        assert z.read('manifest.json')==manifest and z.read('pilot.json')==(H/'pilot.json').read_bytes()
        names=set(m['source_hashes'])|{'manifest.json','pilot.json'}|{f'proofs/{r["row"]}.drat.gz' for r in m['cases'] if r['status']=='UNSAT'}
        assert set(z.namelist())==names and len(z.namelist())==len(names)
        for k,origin in [('verify.py',H/'verify.py'),('encoder.py',H/'encoder.py'),('source/words.gz',H.parent/'adjacent/g9-16-k4-r.txt.gz'),
                         ('source/counts.json',H.parent/'adjacent/counts.json'),('source/physical.py',H.parents[1]/'phase57/spins/physical.py')]:
            assert z.read(k)==origin.read_bytes()
        z.extractall(directory)
        proc=subprocess.run([sys.executable,'-B','verify.py'],cwd=directory,text=True,stdout=subprocess.PIPE,check=True)
        receipt=json.loads(proc.stdout.splitlines()[-1])
    receipt.update(archive_sha256=records['archive_sha256'],manifest_sha256=records['manifest_sha256'],
                   wrapper_cpu_seconds=round(usage()-cpu,4),wrapper_wall_seconds=round(time.monotonic()-st,4))
    if a.receipt:a.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print(receipt)
if __name__=='__main__':main()
