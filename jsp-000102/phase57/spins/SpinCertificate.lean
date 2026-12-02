import SpinStep00
import SpinStep01
import SpinStep02
import SpinStep03
import SpinStep04
import SpinStep05
import SpinStep06
import SpinStep07
import SpinStep08
import SpinStep09
import SpinStep10
import SpinStep11
import SpinStep12
import SpinStep13
import SpinStep14
import SpinStep15
import SpinStep16
import SpinStep17
import SpinAssembly

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

attribute [local irreducible] eval f000 f001 f002 f003 f004 f005 f006 f007 f008 f009 f010 f011 f012 f013 f014 f015 f016 f017 f018 f019 f020 f021 f022 f023 f024 f025 f026 f027 f028 f029 f030 f031 f032 f033 f034 f035 f036 f037 f038 f039 f040 f041 f042 f043 f044 f045 f046 f047 f048 f049 f050 f051 f052 f053 f054 f055 f056 f057 f058 f059 f060 f061 f062 f063 f064 f065 f066 f067 f068 f069 f070 f071 f072 f073 f074 f075 f076 f077 f078 f079 f080 f081 f082 f083 f084 f085 f086 f087 f088 f089 f090 f091 f092 f093 f094 f095 f096 f097 f098 f099 f100 f101 f102 f103 f104 f105 f106 f107 f108 f109 f110 f111 f112 f113 f114 f115 f116 f117 f118 f119 f120 f121 f122 f123 f124 f125 f126 f127 f128 f129 f130 f131 f132 f133 f134 f135 f136 f137 f138 f139 f140 f141 f142 f143 f144 f145 f146 f147 f148 f149 f150 f151 f152 f153 f154 f155 f156 f157 f158 f159 f160 f161 f162 f163 f164 f165 f166 f167 f168 f169 f170 f171 f172 f173 f174 f175 f176 f177 f178 f179
private def pick (i : Nat) : Factor := (if i<90 then (if i<45 then (if i<22 then (if i<11 then (if i<5 then (if i<2 then (if i<1 then f000 else f001) else (if i<3 then f002 else (if i<4 then f003 else f004))) else (if i<8 then (if i<6 then f005 else (if i<7 then f006 else f007)) else (if i<9 then f008 else (if i<10 then f009 else f010)))) else (if i<16 then (if i<13 then (if i<12 then f011 else f012) else (if i<14 then f013 else (if i<15 then f014 else f015))) else (if i<19 then (if i<17 then f016 else (if i<18 then f017 else f018)) else (if i<20 then f019 else (if i<21 then f020 else f021))))) else (if i<33 then (if i<27 then (if i<24 then (if i<23 then f022 else f023) else (if i<25 then f024 else (if i<26 then f025 else f026))) else (if i<30 then (if i<28 then f027 else (if i<29 then f028 else f029)) else (if i<31 then f030 else (if i<32 then f031 else f032)))) else (if i<39 then (if i<36 then (if i<34 then f033 else (if i<35 then f034 else f035)) else (if i<37 then f036 else (if i<38 then f037 else f038))) else (if i<42 then (if i<40 then f039 else (if i<41 then f040 else f041)) else (if i<43 then f042 else (if i<44 then f043 else f044)))))) else (if i<67 then (if i<56 then (if i<50 then (if i<47 then (if i<46 then f045 else f046) else (if i<48 then f047 else (if i<49 then f048 else f049))) else (if i<53 then (if i<51 then f050 else (if i<52 then f051 else f052)) else (if i<54 then f053 else (if i<55 then f054 else f055)))) else (if i<61 then (if i<58 then (if i<57 then f056 else f057) else (if i<59 then f058 else (if i<60 then f059 else f060))) else (if i<64 then (if i<62 then f061 else (if i<63 then f062 else f063)) else (if i<65 then f064 else (if i<66 then f065 else f066))))) else (if i<78 then (if i<72 then (if i<69 then (if i<68 then f067 else f068) else (if i<70 then f069 else (if i<71 then f070 else f071))) else (if i<75 then (if i<73 then f072 else (if i<74 then f073 else f074)) else (if i<76 then f075 else (if i<77 then f076 else f077)))) else (if i<84 then (if i<81 then (if i<79 then f078 else (if i<80 then f079 else f080)) else (if i<82 then f081 else (if i<83 then f082 else f083))) else (if i<87 then (if i<85 then f084 else (if i<86 then f085 else f086)) else (if i<88 then f087 else (if i<89 then f088 else f089))))))) else (if i<135 then (if i<112 then (if i<101 then (if i<95 then (if i<92 then (if i<91 then f090 else f091) else (if i<93 then f092 else (if i<94 then f093 else f094))) else (if i<98 then (if i<96 then f095 else (if i<97 then f096 else f097)) else (if i<99 then f098 else (if i<100 then f099 else f100)))) else (if i<106 then (if i<103 then (if i<102 then f101 else f102) else (if i<104 then f103 else (if i<105 then f104 else f105))) else (if i<109 then (if i<107 then f106 else (if i<108 then f107 else f108)) else (if i<110 then f109 else (if i<111 then f110 else f111))))) else (if i<123 then (if i<117 then (if i<114 then (if i<113 then f112 else f113) else (if i<115 then f114 else (if i<116 then f115 else f116))) else (if i<120 then (if i<118 then f117 else (if i<119 then f118 else f119)) else (if i<121 then f120 else (if i<122 then f121 else f122)))) else (if i<129 then (if i<126 then (if i<124 then f123 else (if i<125 then f124 else f125)) else (if i<127 then f126 else (if i<128 then f127 else f128))) else (if i<132 then (if i<130 then f129 else (if i<131 then f130 else f131)) else (if i<133 then f132 else (if i<134 then f133 else f134)))))) else (if i<157 then (if i<146 then (if i<140 then (if i<137 then (if i<136 then f135 else f136) else (if i<138 then f137 else (if i<139 then f138 else f139))) else (if i<143 then (if i<141 then f140 else (if i<142 then f141 else f142)) else (if i<144 then f143 else (if i<145 then f144 else f145)))) else (if i<151 then (if i<148 then (if i<147 then f146 else f147) else (if i<149 then f148 else (if i<150 then f149 else f150))) else (if i<154 then (if i<152 then f151 else (if i<153 then f152 else f153)) else (if i<155 then f154 else (if i<156 then f155 else f156))))) else (if i<168 then (if i<162 then (if i<159 then (if i<158 then f157 else f158) else (if i<160 then f159 else (if i<161 then f160 else f161))) else (if i<165 then (if i<163 then f162 else (if i<164 then f163 else f164)) else (if i<166 then f165 else (if i<167 then f166 else f167)))) else (if i<174 then (if i<171 then (if i<169 then f168 else (if i<170 then f169 else f170)) else (if i<172 then f171 else (if i<173 then f172 else f173))) else (if i<177 then (if i<175 then f174 else (if i<176 then f175 else f176)) else (if i<178 then f177 else (if i<179 then f178 else f179))))))))
private def ctx (g : Nat → Bool) (i : Nat) := eval (pick i) g
private theorem mapped (keys : List Nat) (fs : List Factor) (g : Nat → Bool) (h : keys.map pick=fs) :
    Spin401Assembly.val (ctx g) keys = score fs g := by
  rw [←h];simp only [Spin401Assembly.val,score,List.map_map,Function.comp_def];rfl
private theorem switchLe {a b c : Int} (h : a=b) (q : b≤c) : a≤c := by cases h;exact q
private theorem finishLe {a b c d : Int} (ha : a=b) (hb : b≤c) (hc : c=d) : a≤d := by cases ha;cases hc;exact hb
private theorem direct99 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [15,16,17] ≤ ctx g 99 := by
  exact switchLe (mapped [15,16,17] [f015,f016,f017] g (by rfl)) (ok99 g)
private theorem direct100 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [1,99] ≤ ctx g 100 := by
  exact switchLe (mapped [1,99] [f001,f099] g (by rfl)) (ok100 g)
private theorem direct101 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [18,19] ≤ ctx g 101 := by
  exact switchLe (mapped [18,19] [f018,f019] g (by rfl)) (ok101 g)
private theorem direct102 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [20,21] ≤ ctx g 102 := by
  exact switchLe (mapped [20,21] [f020,f021] g (by rfl)) (ok102 g)
private theorem direct103 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [30,31] ≤ ctx g 103 := by
  exact switchLe (mapped [30,31] [f030,f031] g (by rfl)) (ok103 g)
private theorem direct104 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [103] ≤ ctx g 104 := by
  exact switchLe (mapped [103] [f103] g (by rfl)) (ok104 g)
private theorem direct105 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [32,33] ≤ ctx g 105 := by
  exact switchLe (mapped [32,33] [f032,f033] g (by rfl)) (ok105 g)
private theorem direct106 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [105] ≤ ctx g 106 := by
  exact switchLe (mapped [105] [f105] g (by rfl)) (ok106 g)
private theorem direct107 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [28,29] ≤ ctx g 107 := by
  exact switchLe (mapped [28,29] [f028,f029] g (by rfl)) (ok107 g)
private theorem direct108 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [42,43] ≤ ctx g 108 := by
  exact switchLe (mapped [42,43] [f042,f043] g (by rfl)) (ok108 g)
private theorem direct109 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [44,45] ≤ ctx g 109 := by
  exact switchLe (mapped [44,45] [f044,f045] g (by rfl)) (ok109 g)
private theorem direct110 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [109] ≤ ctx g 110 := by
  exact switchLe (mapped [109] [f109] g (by rfl)) (ok110 g)
private theorem direct111 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [46,47] ≤ ctx g 111 := by
  exact switchLe (mapped [46,47] [f046,f047] g (by rfl)) (ok111 g)
private theorem direct112 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [62,63] ≤ ctx g 112 := by
  exact switchLe (mapped [62,63] [f062,f063] g (by rfl)) (ok112 g)
private theorem direct113 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [112] ≤ ctx g 113 := by
  exact switchLe (mapped [112] [f112] g (by rfl)) (ok113 g)
private theorem direct114 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [68,69] ≤ ctx g 114 := by
  exact switchLe (mapped [68,69] [f068,f069] g (by rfl)) (ok114 g)
private theorem direct115 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [114] ≤ ctx g 115 := by
  exact switchLe (mapped [114] [f114] g (by rfl)) (ok115 g)
private theorem direct116 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [37,38] ≤ ctx g 116 := by
  exact switchLe (mapped [37,38] [f037,f038] g (by rfl)) (ok116 g)
private theorem direct117 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [48,49] ≤ ctx g 117 := by
  exact switchLe (mapped [48,49] [f048,f049] g (by rfl)) (ok117 g)
private theorem direct118 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [56,57] ≤ ctx g 118 := by
  exact switchLe (mapped [56,57] [f056,f057] g (by rfl)) (ok118 g)
private theorem direct119 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [70,71] ≤ ctx g 119 := by
  exact switchLe (mapped [70,71] [f070,f071] g (by rfl)) (ok119 g)
private theorem direct120 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [119] ≤ ctx g 120 := by
  exact switchLe (mapped [119] [f119] g (by rfl)) (ok120 g)
private theorem direct121 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [50,51] ≤ ctx g 121 := by
  exact switchLe (mapped [50,51] [f050,f051] g (by rfl)) (ok121 g)
private theorem direct122 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [58,59] ≤ ctx g 122 := by
  exact switchLe (mapped [58,59] [f058,f059] g (by rfl)) (ok122 g)
private theorem direct123 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [64,65] ≤ ctx g 123 := by
  exact switchLe (mapped [64,65] [f064,f065] g (by rfl)) (ok123 g)
private theorem direct124 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [72,73] ≤ ctx g 124 := by
  exact switchLe (mapped [72,73] [f072,f073] g (by rfl)) (ok124 g)
private theorem direct125 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [76,77] ≤ ctx g 125 := by
  exact switchLe (mapped [76,77] [f076,f077] g (by rfl)) (ok125 g)
private theorem direct126 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [80,81] ≤ ctx g 126 := by
  exact switchLe (mapped [80,81] [f080,f081] g (by rfl)) (ok126 g)
private theorem direct127 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [126] ≤ ctx g 127 := by
  exact switchLe (mapped [126] [f126] g (by rfl)) (ok127 g)
private theorem direct128 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [52,53] ≤ ctx g 128 := by
  exact switchLe (mapped [52,53] [f052,f053] g (by rfl)) (ok128 g)
private theorem direct129 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [60,61] ≤ ctx g 129 := by
  exact switchLe (mapped [60,61] [f060,f061] g (by rfl)) (ok129 g)
private theorem direct130 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [66,67] ≤ ctx g 130 := by
  exact switchLe (mapped [66,67] [f066,f067] g (by rfl)) (ok130 g)
private theorem direct131 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [74,75] ≤ ctx g 131 := by
  exact switchLe (mapped [74,75] [f074,f075] g (by rfl)) (ok131 g)
private theorem direct132 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [78,79] ≤ ctx g 132 := by
  exact switchLe (mapped [78,79] [f078,f079] g (by rfl)) (ok132 g)
private theorem direct133 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [85,86] ≤ ctx g 133 := by
  exact switchLe (mapped [85,86] [f085,f086] g (by rfl)) (ok133 g)
private theorem direct134 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [133] ≤ ctx g 134 := by
  exact switchLe (mapped [133] [f133] g (by rfl)) (ok134 g)
private theorem direct135 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [87,88] ≤ ctx g 135 := by
  exact switchLe (mapped [87,88] [f087,f088] g (by rfl)) (ok135 g)
private theorem direct136 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [135] ≤ ctx g 136 := by
  exact switchLe (mapped [135] [f135] g (by rfl)) (ok136 g)
private theorem direct137 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [89,90] ≤ ctx g 137 := by
  exact switchLe (mapped [89,90] [f089,f090] g (by rfl)) (ok137 g)
private theorem direct138 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [93,94] ≤ ctx g 138 := by
  exact switchLe (mapped [93,94] [f093,f094] g (by rfl)) (ok138 g)
private theorem direct139 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [138] ≤ ctx g 139 := by
  exact switchLe (mapped [138] [f138] g (by rfl)) (ok139 g)
private theorem direct140 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [91,92] ≤ ctx g 140 := by
  exact switchLe (mapped [91,92] [f091,f092] g (by rfl)) (ok140 g)
private theorem direct141 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [96] ≤ ctx g 141 := by
  exact switchLe (mapped [96] [f096] g (by rfl)) (ok141 g)
private theorem direct142 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [24,25,100] ≤ ctx g 142 := by
  exact switchLe (mapped [24,25,100] [f024,f025,f100] g (by rfl)) (ok142 g)
private theorem direct143 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [8,113,116,120] ≤ ctx g 143 := by
  exact switchLe (mapped [8,113,116,120] [f008,f113,f116,f120] g (by rfl)) (ok143 g)
private theorem direct144 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [0,101,102] ≤ ctx g 144 := by
  exact switchLe (mapped [0,101,102] [f000,f101,f102] g (by rfl)) (ok144 g)
private theorem direct145 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [22,23,144] ≤ ctx g 145 := by
  exact switchLe (mapped [22,23,144] [f022,f023,f144] g (by rfl)) (ok145 g)
private theorem direct146 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [107,145] ≤ ctx g 146 := by
  exact switchLe (mapped [107,145] [f107,f145] g (by rfl)) (ok146 g)
private theorem direct147 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [26,27,141] ≤ ctx g 147 := by
  exact switchLe (mapped [26,27,141] [f026,f027,f141] g (by rfl)) (ok147 g)
private theorem direct148 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [123,125] ≤ ctx g 148 := by
  exact switchLe (mapped [123,125] [f123,f125] g (by rfl)) (ok148 g)
private theorem direct149 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [130,132] ≤ ctx g 149 := by
  exact switchLe (mapped [130,132] [f130,f132] g (by rfl)) (ok149 g)
private theorem direct150 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [124,137] ≤ ctx g 150 := by
  exact switchLe (mapped [124,137] [f124,f137] g (by rfl)) (ok150 g)
private theorem direct151 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [131,140] ≤ ctx g 151 := by
  exact switchLe (mapped [131,140] [f131,f140] g (by rfl)) (ok151 g)
private theorem direct152 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [97,117] ≤ ctx g 152 := by
  exact switchLe (mapped [97,117] [f097,f117] g (by rfl)) (ok152 g)
private theorem direct153 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [82,83,84,142] ≤ ctx g 153 := by
  exact switchLe (mapped [82,83,84,142] [f082,f083,f084,f142] g (by rfl)) (ok153 g)
private theorem direct154 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [98,111] ≤ ctx g 154 := by
  exact switchLe (mapped [98,111] [f098,f111] g (by rfl)) (ok154 g)
private theorem direct155 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [118,154] ≤ ctx g 155 := by
  exact switchLe (mapped [118,154] [f118,f154] g (by rfl)) (ok155 g)
private theorem direct156 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [54,55,155] ≤ ctx g 156 := by
  exact switchLe (mapped [54,55,155] [f054,f055,f155] g (by rfl)) (ok156 g)
private theorem direct157 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [12,134,136,153] ≤ ctx g 157 := by
  exact switchLe (mapped [12,134,136,153] [f012,f134,f136,f153] g (by rfl)) (ok157 g)
private theorem direct158 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [152,156] ≤ ctx g 158 := by
  exact switchLe (mapped [152,156] [f152,f156] g (by rfl)) (ok158 g)
private theorem direct159 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [2,104,106,146] ≤ ctx g 159 := by
  exact switchLe (mapped [2,104,106,146] [f002,f104,f106,f146] g (by rfl)) (ok159 g)
private theorem direct160 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [95,121,122] ≤ ctx g 160 := by
  exact switchLe (mapped [95,121,122] [f095,f121,f122] g (by rfl)) (ok160 g)
private theorem direct161 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [128,129,160] ≤ ctx g 161 := by
  exact switchLe (mapped [128,129,160] [f128,f129,f160] g (by rfl)) (ok161 g)
private theorem direct162 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [147,157] ≤ ctx g 162 := by
  exact switchLe (mapped [147,157] [f147,f157] g (by rfl)) (ok162 g)
private theorem direct163 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [3,108,110,158,159] ≤ ctx g 163 := by
  exact switchLe (mapped [3,108,110,158,159] [f003,f108,f110,f158,f159] g (by rfl)) (ok163 g)
private theorem direct164 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [163] ≤ ctx g 164 := by
  exact switchLe (mapped [163] [f163] g (by rfl)) (ok164 g)
private theorem direct165 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [9,41,115,143,150,151] ≤ ctx g 165 := by
  exact switchLe (mapped [9,41,115,143,150,151] [f009,f041,f115,f143,f150,f151] g (by rfl)) (ok165 g)
private theorem direct166 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [4,36,161,164] ≤ ctx g 166 := by
  exact switchLe (mapped [4,36,161,164] [f004,f036,f161,f164] g (by rfl)) (ok166 g)
private theorem direct167 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [148,162,165] ≤ ctx g 167 := by
  exact switchLe (mapped [148,162,165] [f148,f162,f165] g (by rfl)) (ok167 g)
private theorem direct168 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [166,167] ≤ ctx g 168 := by
  exact switchLe (mapped [166,167] [f166,f167] g (by rfl)) (ok168 g)
private theorem direct169 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [34,35,39,40,168] ≤ ctx g 169 := by
  exact switchLe (mapped [34,35,39,40,168] [f034,f035,f039,f040,f168] g (by rfl)) (ok169 g)
private theorem direct170 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [5,169] ≤ ctx g 170 := by
  exact switchLe (mapped [5,169] [f005,f169] g (by rfl)) (ok170 g)
private theorem direct171 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [6,170] ≤ ctx g 171 := by
  exact switchLe (mapped [6,170] [f006,f170] g (by rfl)) (ok171 g)
private theorem direct172 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [7,149,171] ≤ ctx g 172 := by
  exact switchLe (mapped [7,149,171] [f007,f149,f171] g (by rfl)) (ok172 g)
private theorem direct173 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [172] ≤ ctx g 173 := by
  exact switchLe (mapped [172] [f172] g (by rfl)) (ok173 g)
private theorem direct174 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [173] ≤ ctx g 174 := by
  exact switchLe (mapped [173] [f173] g (by rfl)) (ok174 g)
private theorem direct175 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [10,127,174] ≤ ctx g 175 := by
  exact switchLe (mapped [10,127,174] [f010,f127,f174] g (by rfl)) (ok175 g)
private theorem direct176 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [11,175] ≤ ctx g 176 := by
  exact switchLe (mapped [11,175] [f011,f175] g (by rfl)) (ok176 g)
private theorem direct177 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [176] ≤ ctx g 177 := by
  exact switchLe (mapped [176] [f176] g (by rfl)) (ok177 g)
private theorem direct178 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [13,139,177] ≤ ctx g 178 := by
  exact switchLe (mapped [13,139,177] [f013,f139,f177] g (by rfl)) (ok178 g)
private theorem direct179 (g : Nat → Bool) : Spin401Assembly.val (ctx g) [14,178] ≤ ctx g 179 := by
  exact switchLe (mapped [14,178] [f014,f178] g (by rfl)) (ok179 g)
private theorem order (g : Nat → Bool) : Spin401Assembly.val (ctx g) (List.range 99) = score input g :=
  mapped _ _ _ (by rfl)
theorem score_nonpositive (g : Nat → Bool) : score input g ≤ 0 := by
  have hh := Spin401Assembly.aggregate (ctx g)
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
    (direct149 g)
    (direct150 g)
    (direct151 g)
    (direct152 g)
    (direct153 g)
    (direct154 g)
    (direct155 g)
    (direct156 g)
    (direct157 g)
    (direct158 g)
    (direct159 g)
    (direct160 g)
    (direct161 g)
    (direct162 g)
    (direct163 g)
    (direct164 g)
    (direct165 g)
    (direct166 g)
    (direct167 g)
    (direct168 g)
    (direct169 g)
    (direct170 g)
    (direct171 g)
    (direct172 g)
    (direct173 g)
    (direct174 g)
    (direct175 g)
    (direct176 g)
    (direct177 g)
    (direct178 g)
    (direct179 g)
  have sc : f179.scope=[] := by unfold f179; rfl
  have last : ctx g 179=0 := (same179 g).trans (by rw [sc];rfl)
  exact finishLe (order g).symm hh last
#print axioms score_nonpositive
end Spin401
