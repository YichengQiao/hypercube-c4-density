import Leaves401

namespace Physical57.Row401
open Wedge56 Target56 SpinFactors
set_option maxRecDepth 200000
set_option maxHeartbeats 7000000

theorem physicalScore (g : Graph) : score Spin401.input g = rawScore g := by
  unfold rawScore
  rw [enum_fulls,enum_roles,enum_opps,enum_frees,enum_parities,enum_vs]
  simp only [score,Spin401.input,total,labelOpp,labelNoFull,labelParity,labelVertices,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.natCast_add,Int.cast_ofNat_Int,
    leaf000,leaf001,leaf002,leaf003,leaf004,leaf005,leaf006,leaf007,leaf008,leaf009,leaf010,leaf011,leaf012,leaf013,leaf014,leaf015,leaf016,leaf017,leaf018,leaf019,leaf020,leaf021,leaf022,leaf023,leaf024,leaf025,leaf026,leaf027,leaf028,leaf029,leaf030,leaf031,leaf032,leaf033,leaf034,leaf035,leaf036,leaf037,leaf038,leaf039,leaf040,leaf041,leaf042,leaf043,leaf044,leaf045,leaf046,leaf047,leaf048,leaf049,leaf050,leaf051,leaf052,leaf053,leaf054,leaf055,leaf056,leaf057,leaf058,leaf059,leaf060,leaf061,leaf062,leaf063,leaf064,leaf065,leaf066,leaf067,leaf068,leaf069,leaf070,leaf071,leaf072,leaf073,leaf074,leaf075,leaf076,leaf077,leaf078,leaf079,leaf080,leaf081,leaf082,leaf083,leaf084,leaf085,leaf086,leaf087,leaf088,leaf089,leaf090,leaf091,leaf092,leaf093,leaf094,leaf095,leaf096,leaf097,leaf098]
  omega

#print axioms Physical57.Row401.physicalScore
end Physical57.Row401
