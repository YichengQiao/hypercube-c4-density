import ManifestEntry
import BatchData02
namespace Manifest58.M02
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
def b00 : List Entry := [⟨513,15144783921082329805743726582946023133244278464516,.endpoints⟩,⟨515,8910342899028349136678376936532734534890249283589,.endpoints⟩,⟨521,15147595203342693981646340172745813219011138183172,.endpoints⟩,⟨524,8910342899028342645672858288938621866254895458309,.endpoints⟩]
theorem b00ok : Q8Batch.S02.b00.filter Q8Batch.admitted = b00.map Entry.repair := by decide +kernel
def b01 : List Entry := []
theorem b01ok : Q8Batch.S02.b01.filter Q8Batch.admitted = b01.map Entry.repair := by decide +kernel
def b02 : List Entry := [⟨559,29280111199791850529905184394607962834890823591941,.corners⟩]
theorem b02ok : Q8Batch.S02.b02.filter Q8Batch.admitted = b02.map Entry.repair := by decide +kernel
def b03 : List Entry := []
theorem b03ok : Q8Batch.S02.b03.filter Q8Batch.admitted = b03.map Entry.repair := by decide +kernel
def b04 : List Entry := [⟨590,29280111194347332659170168979267756092277370415109,.corners⟩]
theorem b04ok : Q8Batch.S02.b04.filter Q8Batch.admitted = b04.map Entry.repair := by decide +kernel
def b05 : List Entry := [⟨594,29668311421835272352241467410439089187806177683461,.corners⟩,⟨597,29668311416390754481506451995098882445192724506629,.corners⟩]
theorem b05ok : Q8Batch.S02.b05.filter Q8Batch.admitted = b05.map Entry.repair := by decide +kernel
def b06 : List Entry := [⟨608,12885763807453131281027458383382704268548350429190,.endpoints⟩,⟨609,17749656699505716650432257832920549610207200702470,.endpoints⟩,⟨619,26091398625961759703650296515710935171721945184263,.corners⟩,⟨620,2878725820469597913649366007752270247642865354758,.endpoints⟩]
theorem b06ok : Q8Batch.S02.b06.filter Q8Batch.admitted = b06.map Entry.repair := by decide +kernel
def b07 : List Entry := [⟨624,13091309879425740740663437121905675881210972254214,.corners⟩,⟨625,14188049666572078420526649773139282474604848771078,.corners⟩,⟨627,13091387970156206197083806750928458051199820656646,.corners⟩]
theorem b07ok : Q8Batch.S02.b07.filter Q8Batch.admitted = b07.map Entry.repair := by decide +kernel
def b08 : List Entry := [⟨648,15101922771208627730485117983113370029912435503110,.endpoints⟩,⟨651,13822495568053786540911761868896323850529077768198,.endpoints⟩,⟨654,12177500610279750239654051644801909418049069402118,.endpoints⟩]
theorem b08ok : Q8Batch.S02.b08.filter Q8Batch.admitted = b08.map Entry.repair := by decide +kernel
def b09 : List Entry := [⟨656,12885585401499522301409736414450910739152070815750,.corners⟩,⟨658,13091374047202094466852681419171340160576272746498,.corners⟩,⟨663,12360266416613466517780574431320836276964210788354,.corners⟩]
theorem b09ok : Q8Batch.S02.b09.filter Q8Batch.admitted = b09.map Entry.repair := by decide +kernel
def b10 : List Entry := []
theorem b10ok : Q8Batch.S02.b10.filter Q8Batch.admitted = b10.map Entry.repair := by decide +kernel
def b11 : List Entry := []
theorem b11ok : Q8Batch.S02.b11.filter Q8Batch.admitted = b11.map Entry.repair := by decide +kernel
def b12 : List Entry := [⟨716,24811959891203693668781862832468475512801321832455,.corners⟩,⟨717,24811959967432267262696727444721644185235463622663,.endpoints⟩]
theorem b12ok : Q8Batch.S02.b12.filter Q8Batch.admitted = b12.map Entry.repair := by decide +kernel
def b13 : List Entry := []
theorem b13ok : Q8Batch.S02.b13.filter Q8Batch.admitted = b13.map Entry.repair := by decide +kernel
def b14 : List Entry := []
theorem b14ok : Q8Batch.S02.b14.filter Q8Batch.admitted = b14.map Entry.repair := by decide +kernel
def b15 : List Entry := []
theorem b15ok : Q8Batch.S02.b15.filter Q8Batch.admitted = b15.map Entry.repair := by decide +kernel
def items := b00 ++ b01 ++ b02 ++ b03 ++ b04 ++ b05 ++ b06 ++ b07 ++ b08 ++ b09 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15
theorem ok : Q8Batch.S02.rows.filter Q8Batch.admitted = items.map Entry.repair := by
  simp only [Q8Batch.S02.rows,items,List.filter_append,List.map_append,b00ok,b01ok,b02ok,b03ok,b04ok,b05ok,b06ok,b07ok,b08ok,b09ok,b10ok,b11ok,b12ok,b13ok,b14ok,b15ok]
end Manifest58.M02
