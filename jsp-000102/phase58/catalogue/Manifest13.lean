import ManifestEntry
import BatchData13
namespace Manifest58.M13
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
def b00 : List Entry := []
theorem b00ok : Q8Batch.S13.b00.filter Q8Batch.admitted = b00.map Entry.repair := by decide +kernel
def b01 : List Entry := []
theorem b01ok : Q8Batch.S13.b01.filter Q8Batch.admitted = b01.map Entry.repair := by decide +kernel
def b02 : List Entry := [⟨3361,14779318148520253662182470297593712626050449563652,.corners⟩,⟨3368,10029873851975059805401770292801010035012994621444,.corners⟩,⟨3374,28101944392267854660053380920862952007780565809159,.corners⟩]
theorem b02ok : Q8Batch.S13.b02.filter Q8Batch.admitted = b02.map Entry.repair := by decide +kernel
def b03 : List Entry := []
theorem b03ok : Q8Batch.S13.b03.filter Q8Batch.admitted = b03.map Entry.repair := by decide +kernel
def b04 : List Entry := []
theorem b04ok : Q8Batch.S13.b04.filter Q8Batch.admitted = b04.map Entry.repair := by decide +kernel
def b05 : List Entry := [⟨3423,26456930215486385959207700666927703313909035327492,.corners⟩]
theorem b05ok : Q8Batch.S13.b05.filter Q8Batch.admitted = b05.map Entry.repair := by decide +kernel
def b06 : List Entry := [⟨3432,24994736562167265665325583668796376208693421742081,.endpoints⟩,⟨3433,4523718218123354434673856372265225595792352419841,.supplement⟩,⟨3436,4523718218123354434673856372265225595792352419847,.supplement⟩]
theorem b06ok : Q8Batch.S13.b06.filter Q8Batch.admitted = b06.map Entry.repair := by decide +kernel
def b07 : List Entry := [⟨3442,24080852161386938685320463816239687307732266797063,.endpoints⟩,⟨3443,24446406032334590558116472470373270898804160219143,.endpoints⟩,⟨3451,24080852160307605552743112127441795974784627001351,.endpoints⟩]
theorem b07ok : Q8Batch.S13.b07.filter Q8Batch.admitted = b07.map Entry.repair := by decide +kernel
def b08 : List Entry := [⟨3456,3860326402686066906533339978225221871953187457031,.supplement⟩,⟨3457,25177513869838869768937127819294297725357124515847,.supplement⟩,⟨3460,26524311368299672053987410706094741307958080063495,.endpoints⟩]
theorem b08ok : Q8Batch.S13.b08.filter Q8Batch.admitted = b08.map Entry.repair := by decide +kernel
def b09 : List Entry := [⟨3472,16198561998091229213415946971415408480535355355142,.corners⟩,⟨3477,8064341295603495873418586201376245011669741234181,.corners⟩,⟨3478,19051674720938068117271063768720229874199852789766,.corners⟩,⟨3484,35681889550935195836408328796154380214875040272391,.corners⟩,⟨3485,24789112772303270783400909879383067754347215474695,.corners⟩]
theorem b09ok : Q8Batch.S13.b09.filter Q8Batch.admitted = b09.map Entry.repair := by decide +kernel
def b10 : List Entry := [⟨3488,24583488669492563884365891127666817670144157841415,.corners⟩,⟨3490,24811959880312003365545838846137283052920033540103,.endpoints⟩,⟨3492,29835883001569046269987276546740740840094557042695,.endpoints⟩,⟨3494,30660654965275148618600999212997750235065711884295,.corners⟩]
theorem b10ok : Q8Batch.S13.b10.filter Q8Batch.admitted = b10.map Entry.repair := by decide +kernel
def b11 : List Entry := [⟨3507,36303893340353038445668265871568313714806739728391,.corners⟩,⟨3512,25908231068598488874617723015508366406926225920007,.endpoints⟩,⟨3514,25908621326194945289153859172541272139580028506119,.endpoints⟩,⟨3516,25542364955717972953893524592820395786750832691207,.endpoints⟩]
theorem b11ok : Q8Batch.S13.b11.filter Q8Batch.admitted = b11.map Entry.repair := by decide +kernel
def b12 : List Entry := [⟨3520,30657966484107378305626433447895462749711682801666,.endpoints⟩]
theorem b12ok : Q8Batch.S13.b12.filter Q8Batch.admitted = b12.map Entry.repair := by decide +kernel
def items := b00 ++ b01 ++ b02 ++ b03 ++ b04 ++ b05 ++ b06 ++ b07 ++ b08 ++ b09 ++ b10 ++ b11 ++ b12
theorem ok : Q8Batch.S13.rows.filter Q8Batch.admitted = items.map Entry.repair := by
  simp only [Q8Batch.S13.rows,items,List.filter_append,List.map_append,b00ok,b01ok,b02ok,b03ok,b04ok,b05ok,b06ok,b07ok,b08ok,b09ok,b10ok,b11ok,b12ok]
end Manifest58.M13
