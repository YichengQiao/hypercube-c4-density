import L81SpinStep00
import L81SpinStep01
import L81SpinStep02
import L81SpinStep03
import L81SpinStep04
import L81SpinStep05
import L81SpinStep06
import L81SpinStep07
import L81SpinStep08
import L81SpinStep09
import L81SpinStep10
import L81SpinAssembly

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

attribute [local irreducible] eval f000 f001 f002 f003 f004 f005 f006 f007 f008 f009 f010 f011 f012 f013 f014 f015 f016 f017 f018 f019 f020 f021 f022 f023 f024 f025 f026 f027 f028 f029 f030 f031 f032 f033 f034 f035 f036 f037 f038 f039 f040 f041 f042 f043 f044 f045 f046 f047 f048 f049 f050 f051 f052 f053 f054 f055 f056 f057 f058 f059 f060 f061 f062 f063 f064 f065 f066 f067 f068 f069 f070 f071 f072 f073 f074 f075 f076 f077 f078 f079 f080 f081 f082 f083 f084 f085 f086 f087 f088 f089 f090 f091 f092 f093 f094 f095 f096 f097 f098 f099 f100 f101 f102 f103 f104 f105 f106 f107 f108 f109 f110 f111 f112 f113 f114 f115 f116 f117 f118 f119 f120 f121 f122 f123 f124 f125 f126 f127 f128 f129 f130 f131 f132 f133 f134 f135 f136 f137 f138 f139 f140 f141 f142 f143 f144 f145 f146 f147 f148
private def pick (i : Nat) : Factor := (if i<74 then (if i<37 then (if i<18 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then f000 else f001) else (if i<3 then f002 else f003)) else (if i<6 then (if i<5 then f004 else f005) else (if i<7 then f006 else (if i<8 then f007 else f008)))) else (if i<13 then (if i<11 then (if i<10 then f009 else f010) else (if i<12 then f011 else f012)) else (if i<15 then (if i<14 then f013 else f014) else (if i<16 then f015 else (if i<17 then f016 else f017))))) else (if i<27 then (if i<22 then (if i<20 then (if i<19 then f018 else f019) else (if i<21 then f020 else f021)) else (if i<24 then (if i<23 then f022 else f023) else (if i<25 then f024 else (if i<26 then f025 else f026)))) else (if i<32 then (if i<29 then (if i<28 then f027 else f028) else (if i<30 then f029 else (if i<31 then f030 else f031))) else (if i<34 then (if i<33 then f032 else f033) else (if i<35 then f034 else (if i<36 then f035 else f036)))))) else (if i<55 then (if i<46 then (if i<41 then (if i<39 then (if i<38 then f037 else f038) else (if i<40 then f039 else f040)) else (if i<43 then (if i<42 then f041 else f042) else (if i<44 then f043 else (if i<45 then f044 else f045)))) else (if i<50 then (if i<48 then (if i<47 then f046 else f047) else (if i<49 then f048 else f049)) else (if i<52 then (if i<51 then f050 else f051) else (if i<53 then f052 else (if i<54 then f053 else f054))))) else (if i<64 then (if i<59 then (if i<57 then (if i<56 then f055 else f056) else (if i<58 then f057 else f058)) else (if i<61 then (if i<60 then f059 else f060) else (if i<62 then f061 else (if i<63 then f062 else f063)))) else (if i<69 then (if i<66 then (if i<65 then f064 else f065) else (if i<67 then f066 else (if i<68 then f067 else f068))) else (if i<71 then (if i<70 then f069 else f070) else (if i<72 then f071 else (if i<73 then f072 else f073))))))) else (if i<111 then (if i<92 then (if i<83 then (if i<78 then (if i<76 then (if i<75 then f074 else f075) else (if i<77 then f076 else f077)) else (if i<80 then (if i<79 then f078 else f079) else (if i<81 then f080 else (if i<82 then f081 else f082)))) else (if i<87 then (if i<85 then (if i<84 then f083 else f084) else (if i<86 then f085 else f086)) else (if i<89 then (if i<88 then f087 else f088) else (if i<90 then f089 else (if i<91 then f090 else f091))))) else (if i<101 then (if i<96 then (if i<94 then (if i<93 then f092 else f093) else (if i<95 then f094 else f095)) else (if i<98 then (if i<97 then f096 else f097) else (if i<99 then f098 else (if i<100 then f099 else f100)))) else (if i<106 then (if i<103 then (if i<102 then f101 else f102) else (if i<104 then f103 else (if i<105 then f104 else f105))) else (if i<108 then (if i<107 then f106 else f107) else (if i<109 then f108 else (if i<110 then f109 else f110)))))) else (if i<130 then (if i<120 then (if i<115 then (if i<113 then (if i<112 then f111 else f112) else (if i<114 then f113 else f114)) else (if i<117 then (if i<116 then f115 else f116) else (if i<118 then f117 else (if i<119 then f118 else f119)))) else (if i<125 then (if i<122 then (if i<121 then f120 else f121) else (if i<123 then f122 else (if i<124 then f123 else f124))) else (if i<127 then (if i<126 then f125 else f126) else (if i<128 then f127 else (if i<129 then f128 else f129))))) else (if i<139 then (if i<134 then (if i<132 then (if i<131 then f130 else f131) else (if i<133 then f132 else f133)) else (if i<136 then (if i<135 then f134 else f135) else (if i<137 then f136 else (if i<138 then f137 else f138)))) else (if i<144 then (if i<141 then (if i<140 then f139 else f140) else (if i<142 then f141 else (if i<143 then f142 else f143))) else (if i<146 then (if i<145 then f144 else f145) else (if i<147 then f146 else (if i<148 then f147 else f148))))))))
private def ctx (g : Nat → Bool) (i : Nat) := eval (pick i) g
private theorem mapped (keys : List Nat) (fs : List Factor) (g : Nat → Bool) (h : keys.map pick=fs) :
    Spin491Assembly.val (ctx g) keys = score fs g := by
  rw [←h];simp only [Spin491Assembly.val,score,List.map_map,Function.comp_def];rfl
private theorem switchLe {a b c : Int} (h : a=b) (q : b≤c) : a≤c := by cases h;exact q
private theorem finishLe {a b c d : Int} (ha : a=b) (hb : b≤c) (hc : c=d) : a≤d := by cases ha;cases hc;exact hb
private theorem direct83 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [57] ≤ ctx g 83 := by
  exact switchLe (mapped [57] [f057] g (by rfl)) (ok83 g)
private theorem direct84 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [15,16] ≤ ctx g 84 := by
  exact switchLe (mapped [15,16] [f015,f016] g (by rfl)) (ok84 g)
private theorem direct85 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [17,18,19] ≤ ctx g 85 := by
  exact switchLe (mapped [17,18,19] [f017,f018,f019] g (by rfl)) (ok85 g)
private theorem direct86 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [20,21] ≤ ctx g 86 := by
  exact switchLe (mapped [20,21] [f020,f021] g (by rfl)) (ok86 g)
private theorem direct87 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [86] ≤ ctx g 87 := by
  exact switchLe (mapped [86] [f086] g (by rfl)) (ok87 g)
private theorem direct88 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [22,23] ≤ ctx g 88 := by
  exact switchLe (mapped [22,23] [f022,f023] g (by rfl)) (ok88 g)
private theorem direct89 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [88] ≤ ctx g 89 := by
  exact switchLe (mapped [88] [f088] g (by rfl)) (ok89 g)
private theorem direct90 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [24,25] ≤ ctx g 90 := by
  exact switchLe (mapped [24,25] [f024,f025] g (by rfl)) (ok90 g)
private theorem direct91 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [90] ≤ ctx g 91 := by
  exact switchLe (mapped [90] [f090] g (by rfl)) (ok91 g)
private theorem direct92 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [26,27] ≤ ctx g 92 := by
  exact switchLe (mapped [26,27] [f026,f027] g (by rfl)) (ok92 g)
private theorem direct93 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [28,29] ≤ ctx g 93 := by
  exact switchLe (mapped [28,29] [f028,f029] g (by rfl)) (ok93 g)
private theorem direct94 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [93] ≤ ctx g 94 := by
  exact switchLe (mapped [93] [f093] g (by rfl)) (ok94 g)
private theorem direct95 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [30,31] ≤ ctx g 95 := by
  exact switchLe (mapped [30,31] [f030,f031] g (by rfl)) (ok95 g)
private theorem direct96 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [32,33] ≤ ctx g 96 := by
  exact switchLe (mapped [32,33] [f032,f033] g (by rfl)) (ok96 g)
private theorem direct97 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [96] ≤ ctx g 97 := by
  exact switchLe (mapped [96] [f096] g (by rfl)) (ok97 g)
private theorem direct98 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [34,35] ≤ ctx g 98 := by
  exact switchLe (mapped [34,35] [f034,f035] g (by rfl)) (ok98 g)
private theorem direct99 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [61,62] ≤ ctx g 99 := by
  exact switchLe (mapped [61,62] [f061,f062] g (by rfl)) (ok99 g)
private theorem direct100 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [99] ≤ ctx g 100 := by
  exact switchLe (mapped [99] [f099] g (by rfl)) (ok100 g)
private theorem direct101 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [63,64] ≤ ctx g 101 := by
  exact switchLe (mapped [63,64] [f063,f064] g (by rfl)) (ok101 g)
private theorem direct102 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [101] ≤ ctx g 102 := by
  exact switchLe (mapped [101] [f101] g (by rfl)) (ok102 g)
private theorem direct103 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [43,44] ≤ ctx g 103 := by
  exact switchLe (mapped [43,44] [f043,f044] g (by rfl)) (ok103 g)
private theorem direct104 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [49,50] ≤ ctx g 104 := by
  exact switchLe (mapped [49,50] [f049,f050] g (by rfl)) (ok104 g)
private theorem direct105 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [104] ≤ ctx g 105 := by
  exact switchLe (mapped [104] [f104] g (by rfl)) (ok105 g)
private theorem direct106 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [51,52] ≤ ctx g 106 := by
  exact switchLe (mapped [51,52] [f051,f052] g (by rfl)) (ok106 g)
private theorem direct107 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [106] ≤ ctx g 107 := by
  exact switchLe (mapped [106] [f106] g (by rfl)) (ok107 g)
private theorem direct108 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [65,66] ≤ ctx g 108 := by
  exact switchLe (mapped [65,66] [f065,f066] g (by rfl)) (ok108 g)
private theorem direct109 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [39,40] ≤ ctx g 109 := by
  exact switchLe (mapped [39,40] [f039,f040] g (by rfl)) (ok109 g)
private theorem direct110 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [55,56] ≤ ctx g 110 := by
  exact switchLe (mapped [55,56] [f055,f056] g (by rfl)) (ok110 g)
private theorem direct111 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [71,72] ≤ ctx g 111 := by
  exact switchLe (mapped [71,72] [f071,f072] g (by rfl)) (ok111 g)
private theorem direct112 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [111] ≤ ctx g 112 := by
  exact switchLe (mapped [111] [f111] g (by rfl)) (ok112 g)
private theorem direct113 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [73,74] ≤ ctx g 113 := by
  exact switchLe (mapped [73,74] [f073,f074] g (by rfl)) (ok113 g)
private theorem direct114 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [113] ≤ ctx g 114 := by
  exact switchLe (mapped [113] [f113] g (by rfl)) (ok114 g)
private theorem direct115 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [11,100,112,114] ≤ ctx g 115 := by
  exact switchLe (mapped [11,100,112,114] [f011,f100,f112,f114] g (by rfl)) (ok115 g)
private theorem direct116 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [75,76] ≤ ctx g 116 := by
  exact switchLe (mapped [75,76] [f075,f076] g (by rfl)) (ok116 g)
private theorem direct117 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [116] ≤ ctx g 117 := by
  exact switchLe (mapped [116] [f116] g (by rfl)) (ok117 g)
private theorem direct118 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [12,102,115,117] ≤ ctx g 118 := by
  exact switchLe (mapped [12,102,115,117] [f012,f102,f115,f117] g (by rfl)) (ok118 g)
private theorem direct119 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [77,78,79,83] ≤ ctx g 119 := by
  exact switchLe (mapped [77,78,79,83] [f077,f078,f079,f083] g (by rfl)) (ok119 g)
private theorem direct120 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [119] ≤ ctx g 120 := by
  exact switchLe (mapped [119] [f119] g (by rfl)) (ok120 g)
private theorem direct121 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [7,42,94] ≤ ctx g 121 := by
  exact switchLe (mapped [7,42,94] [f007,f042,f094] g (by rfl)) (ok121 g)
private theorem direct122 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [41,120,121] ≤ ctx g 122 := by
  exact switchLe (mapped [41,120,121] [f041,f120,f121] g (by rfl)) (ok122 g)
private theorem direct123 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [92,95] ≤ ctx g 123 := by
  exact switchLe (mapped [92,95] [f092,f095] g (by rfl)) (ok123 g)
private theorem direct124 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [109,110] ≤ ctx g 124 := by
  exact switchLe (mapped [109,110] [f109,f110] g (by rfl)) (ok124 g)
private theorem direct125 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [3,87,103,105,107] ≤ ctx g 125 := by
  exact switchLe (mapped [3,87,103,105,107] [f003,f087,f103,f105,f107] g (by rfl)) (ok125 g)
private theorem direct126 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [82,98] ≤ ctx g 126 := by
  exact switchLe (mapped [82,98] [f082,f098] g (by rfl)) (ok126 g)
private theorem direct127 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [108,126] ≤ ctx g 127 := by
  exact switchLe (mapped [108,126] [f108,f126] g (by rfl)) (ok127 g)
private theorem direct128 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [58,59,60,127] ≤ ctx g 128 := by
  exact switchLe (mapped [58,59,60,127] [f058,f059,f060,f127] g (by rfl)) (ok128 g)
private theorem direct129 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [13,68,70,118] ≤ ctx g 129 := by
  exact switchLe (mapped [13,68,70,118] [f013,f068,f070,f118] g (by rfl)) (ok129 g)
private theorem direct130 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [53,54,80,81] ≤ ctx g 130 := by
  exact switchLe (mapped [53,54,80,81] [f053,f054,f080,f081] g (by rfl)) (ok130 g)
private theorem direct131 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [0,84,85,89,91,125] ≤ ctx g 131 := by
  exact switchLe (mapped [0,84,85,89,91,125] [f000,f084,f085,f089,f091,f125] g (by rfl)) (ok131 g)
private theorem direct132 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [6,37,38,123,124] ≤ ctx g 132 := by
  exact switchLe (mapped [6,37,38,123,124] [f006,f037,f038,f123,f124] g (by rfl)) (ok132 g)
private theorem direct133 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [1,122,131,132] ≤ ctx g 133 := by
  exact switchLe (mapped [1,122,131,132] [f001,f122,f131,f132] g (by rfl)) (ok133 g)
private theorem direct134 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [36,133] ≤ ctx g 134 := by
  exact switchLe (mapped [36,133] [f036,f133] g (by rfl)) (ok134 g)
private theorem direct135 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [69,129,130] ≤ ctx g 135 := by
  exact switchLe (mapped [69,129,130] [f069,f129,f130] g (by rfl)) (ok135 g)
private theorem direct136 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [67,135] ≤ ctx g 136 := by
  exact switchLe (mapped [67,135] [f067,f135] g (by rfl)) (ok136 g)
private theorem direct137 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [136] ≤ ctx g 137 := by
  exact switchLe (mapped [136] [f136] g (by rfl)) (ok137 g)
private theorem direct138 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [47,48,137] ≤ ctx g 138 := by
  exact switchLe (mapped [47,48,137] [f047,f048,f137] g (by rfl)) (ok138 g)
private theorem direct139 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [2,97,128,134] ≤ ctx g 139 := by
  exact switchLe (mapped [2,97,128,134] [f002,f097,f128,f134] g (by rfl)) (ok139 g)
private theorem direct140 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [45,46,138,139] ≤ ctx g 140 := by
  exact switchLe (mapped [45,46,138,139] [f045,f046,f138,f139] g (by rfl)) (ok140 g)
private theorem direct141 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [4,140] ≤ ctx g 141 := by
  exact switchLe (mapped [4,140] [f004,f140] g (by rfl)) (ok141 g)
private theorem direct142 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [5,141] ≤ ctx g 142 := by
  exact switchLe (mapped [5,141] [f005,f141] g (by rfl)) (ok142 g)
private theorem direct143 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [142] ≤ ctx g 143 := by
  exact switchLe (mapped [142] [f142] g (by rfl)) (ok143 g)
private theorem direct144 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [8,143] ≤ ctx g 144 := by
  exact switchLe (mapped [8,143] [f008,f143] g (by rfl)) (ok144 g)
private theorem direct145 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [9,144] ≤ ctx g 145 := by
  exact switchLe (mapped [9,144] [f009,f144] g (by rfl)) (ok145 g)
private theorem direct146 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [10,145] ≤ ctx g 146 := by
  exact switchLe (mapped [10,145] [f010,f145] g (by rfl)) (ok146 g)
private theorem direct147 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [146] ≤ ctx g 147 := by
  exact switchLe (mapped [146] [f146] g (by rfl)) (ok147 g)
private theorem direct148 (g : Nat → Bool) : Spin491Assembly.val (ctx g) [14,147] ≤ ctx g 148 := by
  exact switchLe (mapped [14,147] [f014,f147] g (by rfl)) (ok148 g)
private theorem order (g : Nat → Bool) : Spin491Assembly.val (ctx g) (List.range 83) = score input g :=
  mapped _ _ _ (by rfl)
theorem score_nonpositive (g : Nat → Bool) : score input g ≤ 0 := by
  have hh := Spin491Assembly.aggregate (ctx g)
    (direct83 g)
    (direct84 g)
    (direct85 g)
    (direct86 g)
    (direct87 g)
    (direct88 g)
    (direct89 g)
    (direct90 g)
    (direct91 g)
    (direct92 g)
    (direct93 g)
    (direct94 g)
    (direct95 g)
    (direct96 g)
    (direct97 g)
    (direct98 g)
    (direct99 g)
    (direct100 g)
    (direct101 g)
    (direct102 g)
    (direct103 g)
    (direct104 g)
    (direct105 g)
    (direct106 g)
    (direct107 g)
    (direct108 g)
    (direct109 g)
    (direct110 g)
    (direct111 g)
    (direct112 g)
    (direct113 g)
    (direct114 g)
    (direct115 g)
    (direct116 g)
    (direct117 g)
    (direct118 g)
    (direct119 g)
    (direct120 g)
    (direct121 g)
    (direct122 g)
    (direct123 g)
    (direct124 g)
    (direct125 g)
    (direct126 g)
    (direct127 g)
    (direct128 g)
    (direct129 g)
    (direct130 g)
    (direct131 g)
    (direct132 g)
    (direct133 g)
    (direct134 g)
    (direct135 g)
    (direct136 g)
    (direct137 g)
    (direct138 g)
    (direct139 g)
    (direct140 g)
    (direct141 g)
    (direct142 g)
    (direct143 g)
    (direct144 g)
    (direct145 g)
    (direct146 g)
    (direct147 g)
    (direct148 g)
  have sc : f148.scope=[] := by unfold f148; rfl
  have last : ctx g 148=0 := (same148 g).trans (by rw [sc];rfl)
  exact finishLe (order g).symm hh last
#print axioms score_nonpositive
end Spin491
