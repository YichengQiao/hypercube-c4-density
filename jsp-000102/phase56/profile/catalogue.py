"""Generate the lossless Lean ledger and reproduce the optional binary conversion hashes."""
import argparse,gzip,hashlib,json
from pathlib import Path

HERE=Path(__file__).resolve().parent
RAW=HERE.parent/'ledger/remaining.txt.gz'
NROWS=256
CHUNK=16

def group(small_names,small_h,large_name,values):
    names=' ++ '.join(small_names)
    rewrites=', '.join(['appendSummary']+small_h)
    return (f'def {large_name} : List Nat := {names}\n'
            f'theorem {large_name}Checked : summary {large_name} = ({values[0]},{values[1]},true) := by\n'
            f'  unfold {large_name}\n  simp only [{rewrites}]\n  rfl\n')

def generate(record):
    raw=gzip.decompress(RAW.read_bytes())
    assert hashlib.sha256(raw).hexdigest()=='64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea'
    rows=[];colors=[]
    for line in raw.splitlines():
        e=list(map(int,line.split()))
        assert len(e)==len(set(e))==15 and all(0<=v<2048 and not (v//8)&(1<<(v%8)) for v in e)
        w=sum(v<<(11*i) for i,v in enumerate(e))
        assert [w>>(11*i)&2047 for i in range(15)]==e
        m=0
        for v in e:m^=1<<(v%8)
        rows.append(w);colors.append(m)
    def admitted(ix):return colors[ix].bit_count() in (1,7)
    allshards=[];allnames=[];allhs=[];outputs={}
    for n,lo in enumerate(range(0,len(rows),NROWS)):
        ns=f'S{n:02}';module=f'BatchData{n:02}';hi=min(lo+NROWS,len(rows));small=[];proofs=[]
        src=f'import Batch\n\nnamespace Q8Batch.{ns}\nset_option maxRecDepth 60000\nset_option maxHeartbeats 2000000\n\n'
        for b,a in enumerate(range(lo,hi,CHUNK)):
            w=f'b{b:02}';z=min(hi,a+CHUNK);small.append(w);proofs.append(w+'Checked')
            src+=f'def {w} : List Nat := [\n  '+',\n  '.join(map(str,rows[a:z]))+']\n'
            src+=f'theorem {w}Checked : summary {w} = ({z-a},{sum(admitted(i) for i in range(a,z))},true) := by decide +kernel\n\n'
        src+=group(small,proofs,'rows',(hi-lo,sum(admitted(i) for i in range(lo,hi))))
        src+=f'\nend Q8Batch.{ns}\n'
        outputs[module+'.lean']=src
        allshards.append(module)
        allnames.append(ns+'.rows')
        allhs.append(ns+'.rowsChecked')
    src=''.join('import '+s+'\n' for s in allshards)+'\nnamespace Q8Batch\nset_option maxRecDepth 60000\nset_option maxHeartbeats 2000000\n'
    src+=group(allnames,allhs,'ledger',(len(rows),sum(admitted(i) for i in range(len(rows)))))
    src+='''
private theorem summaryFields {xs : List Nat} {l k : Nat} (h : summary xs = (l,k,true)) :
    xs.length=l ∧ xs.countP admitted=k ∧ xs.all validRow=true := by
  exact ⟨congrArg Prod.fst h,congrArg (fun z => z.2.1) h,congrArg (fun z => z.2.2) h⟩

theorem ledger_excludes (n : Nat) (hn : n∈ledger) (hr : admitted n=false)
    (g : Q8PlaneParity.Graph)
    (hm : Q8ProfileCertificate.FamilyMatch (toggle (unpack 15 n)) g) : ¬ Q8PlaneParity.isA g :=
  member_excludes ledger (summaryFields (xs:=ledger) (l:=3521) (k:=560) ledgerChecked).2.2 n hn hr g hm

private theorem complements (xs : List Nat) : xs.countP (fun n => !(admitted n)) +
    xs.countP admitted = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : admitted x <;> simp [List.countP_cons,h] <;> omega

private theorem countFromFields (xs : List Nat) (l k r : Nat)
    (h : summary xs = (l,k,true)) (hk : r+k=l) :
    xs.countP (fun n => !(admitted n))=r := by
  obtain ⟨L,K,_ok⟩ := summaryFields h
  have T := complements xs
  omega

theorem rejected_count : ledger.countP (fun n => !(admitted n))=2961 :=
  countFromFields ledger 3521 560 2961 ledgerChecked (by decide)

#print axioms ledger_excludes
#print axioms rejected_count
end Q8Batch
'''
    outputs['BatchCatalogue.lean']=src
    def out(path,data):
        if record:path.write_bytes(data)
        assert path.read_bytes()==data,path
    for f,s in outputs.items():out(HERE/f,s.encode())
    digest=lambda b:hashlib.sha256(b).hexdigest()
    metadata={'rows':len(rows),'row_width':15,'bits_per_sparse_edge':11,
              'raw_bytes_sha256':digest(raw),
              'rows_unsigned_21_bytes_little_endian_sha256':digest(b''.join(n.to_bytes(21,'little') for n in rows)),
              'one_direction_parity_mask_byte_per_row_sha256':digest(bytes(colors)),
              'admitted_row_indices': [i for i in range(len(rows)) if admitted(i)],
              'generated_module_sha256':{f:digest(s.encode()) for f,s in outputs.items()}}
    out(HERE/'batch-input.json',(json.dumps(metadata,indent=1)+'\n').encode())
    print(len(rows),'rows;',len(metadata['admitted_row_indices']),'pass;',metadata['rows_unsigned_21_bytes_little_endian_sha256'])

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');generate(p.parse_args().record)
