import BatchCatalogue
import Manifest00
import Manifest01
import Manifest02
import Manifest03
import Manifest04
import Manifest05
import Manifest06
import Manifest07
import Manifest08
import Manifest09
import Manifest10
import Manifest11
import Manifest12
import Manifest13
namespace Manifest58
open Q8Batch
set_option maxRecDepth 60000
def manifest := M00.items ++ M01.items ++ M02.items ++ M03.items ++ M04.items ++ M05.items ++ M06.items ++ M07.items ++ M08.items ++ M09.items ++ M10.items ++ M11.items ++ M12.items ++ M13.items
theorem coverage : ledger.filter admitted = manifest.map Entry.repair := by
  simp only [ledger,manifest,List.map_append,List.filter_append,M00.ok,M01.ok,M02.ok,M03.ok,M04.ok,M05.ok,M06.ok,M07.ok,M08.ok,M09.ok,M10.ok,M11.ok,M12.ok,M13.ok]
theorem methodCounts :
    (manifest.countP (fun e => e.method == .row401),
     manifest.countP (fun e => e.method == .endpoints),
     manifest.countP (fun e => e.method == .corners),
     manifest.countP (fun e => e.method == .supplement),
     manifest.countP (fun e => e.method == .completedParity)) = (1,183,349,26,1) := by decide +kernel
theorem routes (w : Nat) (hm : w∈ledger) (g : Q8PlaneParity.Graph)
    (hh : Q8ProfileCertificate.FamilyMatch (toggle (unpack 15 w)) g) (ha : Q8PlaneParity.isA g) :
    ∃ e ∈ manifest, e.repair=w := by
  have ok : admitted w=true := by
    cases h : admitted w with
    | true => rfl
    | false => exact False.elim (ledger_excludes w hm h g hh ha)
  have h : w ∈ ledger.filter admitted := List.mem_filter.mpr ⟨hm,ok⟩
  rw [coverage] at h
  exact List.mem_map.mp h
#print axioms Manifest58.coverage
#print axioms Manifest58.routes
end Manifest58
