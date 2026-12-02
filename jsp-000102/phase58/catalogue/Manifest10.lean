import ManifestEntry
import BatchData10
namespace Manifest58.M10
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
def b00 : List Entry := []
theorem b00ok : Q8Batch.S10.b00.filter Q8Batch.admitted = b00.map Entry.repair := by decide +kernel
def b01 : List Entry := [⟨2579,30292591107420496040129037280291870578901923155975,.corners⟩,⟨2588,26639592946197465468977376810282350695712009773060,.corners⟩,⟨2589,24423558913431525415723537734738342521990369300487,.endpoints⟩,⟨2590,24629182939981781908261210955809513577727913906178,.corners⟩]
theorem b01ok : Q8Batch.S10.b01.filter Q8Batch.admitted = b01.map Entry.repair := by decide +kernel
def b02 : List Entry := [⟨2593,9207377745755527177343067611088070347844464173060,.corners⟩,⟨2600,26337261721759918372820140820462419886760307744772,.endpoints⟩,⟨2601,26902806021632749561919672481781944903273457688580,.endpoints⟩,⟨2603,30292412614341294572511231583644810567172803809287,.corners⟩,⟨2605,35390176019573339205100888423023757487382355537927,.corners⟩]
theorem b02ok : Q8Batch.S10.b02.filter Q8Batch.admitted = b02.map Entry.repair := by decide +kernel
def b03 : List Entry := [⟨2613,35572952894553388810923418016849373966456055691271,.corners⟩]
theorem b03ok : Q8Batch.S10.b03.filter Q8Batch.admitted = b03.map Entry.repair := by decide +kernel
def b04 : List Entry := []
theorem b04ok : Q8Batch.S10.b04.filter Q8Batch.admitted = b04.map Entry.repair := by decide +kernel
def b05 : List Entry := []
theorem b05ok : Q8Batch.S10.b05.filter Q8Batch.admitted = b05.map Entry.repair := by decide +kernel
def b06 : List Entry := [⟨2666,25783040611585848991279599363044591011338217625603,.corners⟩,⟨2670,24623493542708861191715065743806224820751520780290,.corners⟩,⟨2671,24629183016207691871896728090154913445465273956359,.corners⟩]
theorem b06ok : Q8Batch.S10.b06.filter Q8Batch.admitted = b06.map Entry.repair := by decide +kernel
def b07 : List Entry := [⟨2675,38679993194211257991305719544584662802996234579975,.endpoints⟩,⟨2677,30660654965820152866694384703207541154404892751879,.corners⟩,⟨2678,36303893340353029358514559134308947929393147181063,.corners⟩]
theorem b07ok : Q8Batch.S10.b07.filter Q8Batch.admitted = b07.map Entry.repair := by decide +kernel
def b08 : List Entry := [⟨2688,24629182852826914633189417569971023000063178749954,.corners⟩,⟨2691,24446406048670838284691575519275750311712845238273,.endpoints⟩]
theorem b08ok : Q8Batch.S10.b08.filter Q8Batch.admitted = b08.map Entry.repair := by decide +kernel
def b09 : List Entry := []
theorem b09ok : Q8Batch.S10.b09.filter Q8Batch.admitted = b09.map Entry.repair := by decide +kernel
def b10 : List Entry := [⟨2725,23820040252004566986925382310197599279001282562049,.corners⟩,⟨2729,9182355214778631650640463027437780466227568730116,.endpoints⟩,⟨2730,4591333723498740652562313325414511249986938755075,.endpoints⟩,⟨2731,7331649293494183624194222386757541911841812273155,.endpoints⟩,⟨2732,15028361764102243323455202358302912544851298902020,.endpoints⟩,⟨2733,7514336998160546488969682990847077289298803841027,.endpoints⟩,⟨2734,14593586038051824843346660305091169471119803584514,.corners⟩,⟨2735,4706417241987552630540549192769965194368549675012,.corners⟩]
theorem b10ok : Q8Batch.S10.b10.filter Q8Batch.admitted = b10.map Entry.repair := by decide +kernel
def b11 : List Entry := [⟨2736,24811959934783766632811694135919796602566533484546,.endpoints⟩,⟨2740,9364786373677871772333724938250607550761044844548,.corners⟩]
theorem b11ok : Q8Batch.S10.b11.filter Q8Batch.admitted = b11.map Entry.repair := by decide +kernel
def b12 : List Entry := [⟨2759,26902806021648706790777942930846003786632235360260,.endpoints⟩]
theorem b12ok : Q8Batch.S10.b12.filter Q8Batch.admitted = b12.map Entry.repair := by decide +kernel
def b13 : List Entry := []
theorem b13ok : Q8Batch.S10.b13.filter Q8Batch.admitted = b13.map Entry.repair := by decide +kernel
def b14 : List Entry := []
theorem b14ok : Q8Batch.S10.b14.filter Q8Batch.admitted = b14.map Entry.repair := by decide +kernel
def b15 : List Entry := [⟨2802,9481543085456170365243528376024531017618679687172,.endpoints⟩,⟨2803,24446406065001731843031471404415220219793563996167,.endpoints⟩,⟨2805,38130402330437906661837810451352504117163676692486,.corners⟩]
theorem b15ok : Q8Batch.S10.b15.filter Q8Batch.admitted = b15.map Entry.repair := by decide +kernel
def items := b00 ++ b01 ++ b02 ++ b03 ++ b04 ++ b05 ++ b06 ++ b07 ++ b08 ++ b09 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15
theorem ok : Q8Batch.S10.rows.filter Q8Batch.admitted = items.map Entry.repair := by
  simp only [Q8Batch.S10.rows,items,List.filter_append,List.map_append,b00ok,b01ok,b02ok,b03ok,b04ok,b05ok,b06ok,b07ok,b08ok,b09ok,b10ok,b11ok,b12ok,b13ok,b14ok,b15ok]
end Manifest58.M10
