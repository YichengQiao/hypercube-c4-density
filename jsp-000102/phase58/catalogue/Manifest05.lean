import ManifestEntry
import BatchData05
namespace Manifest58.M05
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
def b00 : List Entry := [⟨1282,24629171784154007588247532048457665306750902892551,.corners⟩,⟨1294,20538142423847759841384741227840271281675374190596,.corners⟩]
theorem b00ok : Q8Batch.S05.b00.filter Q8Batch.admitted = b00.map Entry.repair := by decide +kernel
def b01 : List Entry := [⟨1310,18003517325040645806707301659693352438871468584966,.endpoints⟩]
theorem b01ok : Q8Batch.S05.b01.filter Q8Batch.admitted = b01.map Entry.repair := by decide +kernel
def b02 : List Entry := [⟨1312,18186294232687802793975328406655978409774484074502,.endpoints⟩,⟨1313,12154653491379339044852707605110119284574267656198,.endpoints⟩,⟨1314,12885607713136415029494478612742978439450720251910,.endpoints⟩,⟨1315,4318082480138559077987397564965293557231529248770,.corners⟩,⟨1317,6488569408823804725024141151044513784974255605762,.corners⟩,⟨1321,7722192308501386294751953372628623287137679206405,.corners⟩,⟨1325,7813536160834574217510755633618024237978812966917,.corners⟩]
theorem b02ok : Q8Batch.S05.b02.filter Q8Batch.admitted = b02.map Entry.repair := by decide +kernel
def b03 : List Entry := [⟨1331,12954282944486142881092509391721935642209305006087,.corners⟩,⟨1335,12954282943802918388747759297692266111809798311943,.corners⟩,⟨1341,24788934355436703855146045542412335493072145108999,.endpoints⟩]
theorem b03ok : Q8Batch.S05.b03.filter Q8Batch.admitted = b03.map Entry.repair := by decide +kernel
def b04 : List Entry := [⟨1354,24446406032334623050537586126494481549335541600263,.endpoints⟩,⟨1356,24423558918878729985705496066849209201566637117447,.corners⟩,⟨1359,13456941850848568455482673859078857557446320216070,.endpoints⟩]
theorem b04ok : Q8Batch.S05.b04.filter Q8Batch.admitted = b04.map Entry.repair := by decide +kernel
def b05 : List Entry := [⟨1361,24400711805420175630415093761134700972689745530887,.endpoints⟩,⟨1363,24423558918878729684638166759939618293297430155271,.endpoints⟩,⟨1366,24423558918878730009156722231828969631554931281927,.endpoints⟩]
theorem b05ok : Q8Batch.S05.b05.filter Q8Batch.admitted = b05.map Entry.repair := by decide +kernel
def b06 : List Entry := [⟨1382,38120440179623603443560778517316556742219259725828,.corners⟩,⟨1386,16197915619660059670505506026572311447380271581188,.corners⟩]
theorem b06ok : Q8Batch.S05.b06.filter Q8Batch.admitted = b06.map Entry.repair := by decide +kernel
def b07 : List Entry := [⟨1403,2695948792981885099228404336768920921262119745543,.endpoints⟩]
theorem b07ok : Q8Batch.S05.b07.filter Q8Batch.admitted = b07.map Entry.repair := by decide +kernel
def b08 : List Entry := [⟨1409,2695948792981885100496983392026614357964997294087,.corners⟩]
theorem b08ok : Q8Batch.S05.b08.filter Q8Batch.admitted = b08.map Entry.repair := by decide +kernel
def b09 : List Entry := []
theorem b09ok : Q8Batch.S05.b09.filter Q8Batch.admitted = b09.map Entry.repair := by decide +kernel
def b10 : List Entry := []
theorem b10ok : Q8Batch.S05.b10.filter Q8Batch.admitted = b10.map Entry.repair := by decide +kernel
def b11 : List Entry := [⟨1464,27734974397911192823384959471616646131730872291335,.corners⟩]
theorem b11ok : Q8Batch.S05.b11.filter Q8Batch.admitted = b11.map Entry.repair := by decide +kernel
def b12 : List Entry := []
theorem b12ok : Q8Batch.S05.b12.filter Q8Batch.admitted = b12.map Entry.repair := by decide +kernel
def b13 : List Entry := []
theorem b13ok : Q8Batch.S05.b13.filter Q8Batch.admitted = b13.map Entry.repair := by decide +kernel
def b14 : List Entry := []
theorem b14ok : Q8Batch.S05.b14.filter Q8Batch.admitted = b14.map Entry.repair := by decide +kernel
def b15 : List Entry := []
theorem b15ok : Q8Batch.S05.b15.filter Q8Batch.admitted = b15.map Entry.repair := by decide +kernel
def items := b00 ++ b01 ++ b02 ++ b03 ++ b04 ++ b05 ++ b06 ++ b07 ++ b08 ++ b09 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15
theorem ok : Q8Batch.S05.rows.filter Q8Batch.admitted = items.map Entry.repair := by
  simp only [Q8Batch.S05.rows,items,List.filter_append,List.map_append,b00ok,b01ok,b02ok,b03ok,b04ok,b05ok,b06ok,b07ok,b08ok,b09ok,b10ok,b11ok,b12ok,b13ok,b14ok,b15ok]
end Manifest58.M05
