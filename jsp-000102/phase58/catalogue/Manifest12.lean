import ManifestEntry
import BatchData12
namespace Manifest58.M12
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
def b00 : List Entry := [⟨3072,12954282944483483122589636527071867223213713952775,.corners⟩,⟨3073,7105420505297310800849915492725522232431903543303,.corners⟩,⟨3076,25725844473019554165300257191087292053246286264327,.corners⟩,⟨3077,9847096900750484339779581869949782959012393805828,.endpoints⟩,⟨3080,9847096900750484339779581869949782959011856934916,.corners⟩]
theorem b00ok : Q8Batch.S12.b00.filter Q8Batch.admitted = b00.map Entry.repair := by decide +kernel
def b01 : List Entry := []
theorem b01ok : Q8Batch.S12.b01.filter Q8Batch.admitted = b01.map Entry.repair := by decide +kernel
def b02 : List Entry := [⟨3108,26519949426425978786303591770916380339100960448516,.corners⟩,⟨3113,24606335870084687426030394840955352694848596496386,.corners⟩]
theorem b02ok : Q8Batch.S12.b02.filter Q8Batch.admitted = b02.map Entry.repair := by decide +kernel
def b03 : List Entry := [⟨3129,3632680744302913434073845392396718410912264898564,.corners⟩,⟨3132,14782041300893558783922320156009140278824116701188,.corners⟩,⟨3135,4363442718804092553464353292456902321450787031044,.corners⟩]
theorem b03ok : Q8Batch.S12.b03.filter Q8Batch.admitted = b03.map Entry.repair := by decide +kernel
def b04 : List Entry := [⟨3139,27188059995661275044394777664091883962734510897159,.corners⟩,⟨3140,10257664709856917649767625241353484864116066656260,.corners⟩,⟨3142,3632680744305573188139629855266852940896796690436,.corners⟩,⟨3145,15147482333032398680183854674155011792024310407172,.endpoints⟩]
theorem b04ok : Q8Batch.S12.b04.filter Q8Batch.admitted = b04.map Entry.repair := by decide +kernel
def b05 : List Entry := [⟨3152,4912119402718033865444095613348205444464992346117,.endpoints⟩,⟨3162,14782041300420354916130930039076406798736747939844,.corners⟩,⟨3166,14782041300425670529406029768747000193605435410436,.endpoints⟩]
theorem b05ok : Q8Batch.S12.b05.filter Q8Batch.admitted = b05.map Entry.repair := by decide +kernel
def b06 : List Entry := []
theorem b06ok : Q8Batch.S12.b06.filter Q8Batch.admitted = b06.map Entry.repair := by decide +kernel
def b07 : List Entry := []
theorem b07ok : Q8Batch.S12.b07.filter Q8Batch.admitted = b07.map Entry.repair := by decide +kernel
def b08 : List Entry := [⟨3208,24629160639231257393346509528535671103823225600001,.corners⟩]
theorem b08ok : Q8Batch.S12.b08.filter Q8Batch.admitted = b08.map Entry.repair := by decide +kernel
def b09 : List Entry := []
theorem b09ok : Q8Batch.S12.b09.filter Q8Batch.admitted = b09.map Entry.repair := by decide +kernel
def b10 : List Entry := []
theorem b10ok : Q8Batch.S12.b10.filter Q8Batch.admitted = b10.map Entry.repair := by decide +kernel
def b11 : List Entry := []
theorem b11ok : Q8Batch.S12.b11.filter Q8Batch.admitted = b11.map Entry.repair := by decide +kernel
def b12 : List Entry := []
theorem b12ok : Q8Batch.S12.b12.filter Q8Batch.admitted = b12.map Entry.repair := by decide +kernel
def b13 : List Entry := []
theorem b13ok : Q8Batch.S12.b13.filter Q8Batch.admitted = b13.map Entry.repair := by decide +kernel
def b14 : List Entry := []
theorem b14ok : Q8Batch.S12.b14.filter Q8Batch.admitted = b14.map Entry.repair := by decide +kernel
def b15 : List Entry := []
theorem b15ok : Q8Batch.S12.b15.filter Q8Batch.admitted = b15.map Entry.repair := by decide +kernel
def items := b00 ++ b01 ++ b02 ++ b03 ++ b04 ++ b05 ++ b06 ++ b07 ++ b08 ++ b09 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15
theorem ok : Q8Batch.S12.rows.filter Q8Batch.admitted = items.map Entry.repair := by
  simp only [Q8Batch.S12.rows,items,List.filter_append,List.map_append,b00ok,b01ok,b02ok,b03ok,b04ok,b05ok,b06ok,b07ok,b08ok,b09ok,b10ok,b11ok,b12ok,b13ok,b14ok,b15ok]
end Manifest58.M12
