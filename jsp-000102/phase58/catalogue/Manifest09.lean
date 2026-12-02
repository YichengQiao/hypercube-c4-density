import ManifestEntry
import BatchData09
namespace Manifest58.M09
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
def b00 : List Entry := []
theorem b00ok : Q8Batch.S09.b00.filter Q8Batch.admitted = b00.map Entry.repair := by decide +kernel
def b01 : List Entry := [⟨2323,14782041300898949682332432503467968451259842715652,.endpoints⟩,⟨2324,14598594995700411516198497076114291841882713509894,.corners⟩,⟨2325,35755729845777409927677096467020857598808808255495,.corners⟩,⟨2326,13502624943726630259250510322360111970598667704326,.corners⟩,⟨2327,13137071052139914050449164280888230000795920125958,.corners⟩,⟨2332,25794051258626526059084388960475359669154375290887,.endpoints⟩,⟨2333,36481148220688387221459345275688085608133533143042,.corners⟩,⟨2335,25908576730149060905418515438919159849875004215303,.endpoints⟩]
theorem b01ok : Q8Batch.S09.b01.filter Q8Batch.admitted = b01.map Entry.repair := by decide +kernel
def b02 : List Entry := [⟨2337,24811736791147030273230962108710406222414195243015,.corners⟩]
theorem b02ok : Q8Batch.S09.b02.filter Q8Batch.admitted = b02.map Entry.repair := by decide +kernel
def b03 : List Entry := [⟨2352,41033413010506246942351557124539912184773126158343,.corners⟩]
theorem b03ok : Q8Batch.S09.b03.filter Q8Batch.admitted = b03.map Entry.repair := by decide +kernel
def b04 : List Entry := [⟨2370,11103297828681980268663392576893629267237121583109,.corners⟩,⟨2373,5597320840510238658747830203936667300989954449412,.corners⟩]
theorem b04ok : Q8Batch.S09.b04.filter Q8Batch.admitted = b04.map Entry.repair := by decide +kernel
def b05 : List Entry := []
theorem b05ok : Q8Batch.S09.b05.filter Q8Batch.admitted = b05.map Entry.repair := by decide +kernel
def b06 : List Entry := []
theorem b06ok : Q8Batch.S09.b06.filter Q8Batch.admitted = b06.map Entry.repair := by decide +kernel
def b07 : List Entry := []
theorem b07ok : Q8Batch.S09.b07.filter Q8Batch.admitted = b07.map Entry.repair := by decide +kernel
def b08 : List Entry := []
theorem b08ok : Q8Batch.S09.b08.filter Q8Batch.admitted = b08.map Entry.repair := by decide +kernel
def b09 : List Entry := [⟨2448,36481148220717635429029795883691441081827582851079,.corners⟩,⟨2451,25908543584006716266628580582045048422393863813127,.corners⟩]
theorem b09ok : Q8Batch.S09.b09.filter Q8Batch.admitted = b09.map Entry.repair := by decide +kernel
def b10 : List Entry := [⟨2472,13274164758000032236521306892911154148601199882246,.endpoints⟩,⟨2474,13274142457254833705898165357192881500239693901830,.corners⟩,⟨2478,13639551486488070987108927014553060331133459263494,.endpoints⟩,⟨2479,13274164758000032236521618493630727971884956151814,.endpoints⟩]
theorem b10ok : Q8Batch.S09.b10.filter Q8Batch.admitted = b10.map Entry.repair := by decide +kernel
def b11 : List Entry := [⟨2488,14662986354769517593904281150123841789937315766276,.endpoints⟩,⟨2489,14662975204396918328592710533380432917585209614340,.endpoints⟩]
theorem b11ok : Q8Batch.S09.b11.filter Q8Batch.admitted = b11.map Entry.repair := by decide +kernel
def b12 : List Entry := [⟨2503,35390175986906230201539463027017026965473379514374,.endpoints⟩,⟨2505,24606335821078666246148361125029274248473938513926,.endpoints⟩]
theorem b12ok : Q8Batch.S09.b12.filter Q8Batch.admitted = b12.map Entry.repair := by decide +kernel
def b13 : List Entry := [⟨2514,18182056274044717488403074355519975213669181071361,.corners⟩,⟨2517,17615116281934278690895595001416866969511320897540,.corners⟩,⟨2519,24629182852826914652205415269529039945607166343170,.corners⟩]
theorem b13ok : Q8Batch.S09.b13.filter Q8Batch.admitted = b13.map Entry.repair := by decide +kernel
def b14 : List Entry := [⟨2528,36024250504068206345587503985646368520101718675463,.corners⟩]
theorem b14ok : Q8Batch.S09.b14.filter Q8Batch.admitted = b14.map Entry.repair := by decide +kernel
def b15 : List Entry := [⟨2544,17816546994885308093766862122914218538445133883396,.corners⟩,⟨2547,9364786373661914543475454489186548667402267172868,.corners⟩]
theorem b15ok : Q8Batch.S09.b15.filter Q8Batch.admitted = b15.map Entry.repair := by decide +kernel
def items := b00 ++ b01 ++ b02 ++ b03 ++ b04 ++ b05 ++ b06 ++ b07 ++ b08 ++ b09 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15
theorem ok : Q8Batch.S09.rows.filter Q8Batch.admitted = items.map Entry.repair := by
  simp only [Q8Batch.S09.rows,items,List.filter_append,List.map_append,b00ok,b01ok,b02ok,b03ok,b04ok,b05ok,b06ok,b07ok,b08ok,b09ok,b10ok,b11ok,b12ok,b13ok,b14ok,b15ok]
end Manifest58.M09
