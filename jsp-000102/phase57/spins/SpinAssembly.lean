import Std
namespace Spin401Assembly
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

def val (v : Nat → Int) (l : List Nat) : Int := (l.map v).sum
private theorem vappend (v : Nat → Int) (as bs : List Nat) : val v (as++bs)=val v as+val v bs := by
  induction as with
  | nil => exact (Int.zero_add _).symm
  | cons x t ih =>
    change v x + val v (t++bs) = (v x + val v t)+val v bs
    rw [ih,Int.add_assoc]
private theorem merge (v : Nat → Int) {as bs : List Nat} {a b : Int}
    (ha : val v as ≤ a) (hb : val v bs ≤ b) : val v (as++bs) ≤ a+b := by
  rw [vappend];exact Int.add_le_add ha hb
private theorem baseLeaf (v : Nat → Int) (i : Nat) : val v [i] ≤ v i := by
  change v i + 0 ≤ v i
  rw [Int.add_zero];exact Int.le_refl _
private theorem emptyLeaf (v : Nat → Int) : val v [] ≤ 0 := Int.le_refl 0
private theorem valPerm (v : Nat → Int) {as bs : List Nat} (p : as.Perm bs) : val v as=val v bs := by
  induction p with
  | nil => rfl
  | cons a h ih => exact congrArg (v a + ·) ih
  | swap a b t =>
    change v b + (v a + val v t) = v a + (v b + val v t)
    omega
  | trans _ _ h k => exact h.trans k

private def leaf99 : List Nat := ([15] ++ ([16] ++ ([17] ++ [])))
private def leaf100 : List Nat := ([1] ++ (leaf99 ++ []))
private def leaf101 : List Nat := ([18] ++ ([19] ++ []))
private def leaf102 : List Nat := ([20] ++ ([21] ++ []))
private def leaf103 : List Nat := ([30] ++ ([31] ++ []))
private def leaf104 : List Nat := (leaf103 ++ [])
private def leaf105 : List Nat := ([32] ++ ([33] ++ []))
private def leaf106 : List Nat := (leaf105 ++ [])
private def leaf107 : List Nat := ([28] ++ ([29] ++ []))
private def leaf108 : List Nat := ([42] ++ ([43] ++ []))
private def leaf109 : List Nat := ([44] ++ ([45] ++ []))
private def leaf110 : List Nat := (leaf109 ++ [])
private def leaf111 : List Nat := ([46] ++ ([47] ++ []))
private def leaf112 : List Nat := ([62] ++ ([63] ++ []))
private def leaf113 : List Nat := (leaf112 ++ [])
private def leaf114 : List Nat := ([68] ++ ([69] ++ []))
private def leaf115 : List Nat := (leaf114 ++ [])
private def leaf116 : List Nat := ([37] ++ ([38] ++ []))
private def leaf117 : List Nat := ([48] ++ ([49] ++ []))
private def leaf118 : List Nat := ([56] ++ ([57] ++ []))
private def leaf119 : List Nat := ([70] ++ ([71] ++ []))
private def leaf120 : List Nat := (leaf119 ++ [])
private def leaf121 : List Nat := ([50] ++ ([51] ++ []))
private def leaf122 : List Nat := ([58] ++ ([59] ++ []))
private def leaf123 : List Nat := ([64] ++ ([65] ++ []))
private def leaf124 : List Nat := ([72] ++ ([73] ++ []))
private def leaf125 : List Nat := ([76] ++ ([77] ++ []))
private def leaf126 : List Nat := ([80] ++ ([81] ++ []))
private def leaf127 : List Nat := (leaf126 ++ [])
private def leaf128 : List Nat := ([52] ++ ([53] ++ []))
private def leaf129 : List Nat := ([60] ++ ([61] ++ []))
private def leaf130 : List Nat := ([66] ++ ([67] ++ []))
private def leaf131 : List Nat := ([74] ++ ([75] ++ []))
private def leaf132 : List Nat := ([78] ++ ([79] ++ []))
private def leaf133 : List Nat := ([85] ++ ([86] ++ []))
private def leaf134 : List Nat := (leaf133 ++ [])
private def leaf135 : List Nat := ([87] ++ ([88] ++ []))
private def leaf136 : List Nat := (leaf135 ++ [])
private def leaf137 : List Nat := ([89] ++ ([90] ++ []))
private def leaf138 : List Nat := ([93] ++ ([94] ++ []))
private def leaf139 : List Nat := (leaf138 ++ [])
private def leaf140 : List Nat := ([91] ++ ([92] ++ []))
private def leaf141 : List Nat := ([96] ++ [])
private def leaf142 : List Nat := ([24] ++ ([25] ++ (leaf100 ++ [])))
private def leaf143 : List Nat := ([8] ++ (leaf113 ++ (leaf116 ++ (leaf120 ++ []))))
private def leaf144 : List Nat := ([0] ++ (leaf101 ++ (leaf102 ++ [])))
private def leaf145 : List Nat := ([22] ++ ([23] ++ (leaf144 ++ [])))
private def leaf146 : List Nat := (leaf107 ++ (leaf145 ++ []))
private def leaf147 : List Nat := ([26] ++ ([27] ++ (leaf141 ++ [])))
private def leaf148 : List Nat := (leaf123 ++ (leaf125 ++ []))
private def leaf149 : List Nat := (leaf130 ++ (leaf132 ++ []))
private def leaf150 : List Nat := (leaf124 ++ (leaf137 ++ []))
private def leaf151 : List Nat := (leaf131 ++ (leaf140 ++ []))
private def leaf152 : List Nat := ([97] ++ (leaf117 ++ []))
private def leaf153 : List Nat := ([82] ++ ([83] ++ ([84] ++ (leaf142 ++ []))))
private def leaf154 : List Nat := ([98] ++ (leaf111 ++ []))
private def leaf155 : List Nat := (leaf118 ++ (leaf154 ++ []))
private def leaf156 : List Nat := ([54] ++ ([55] ++ (leaf155 ++ [])))
private def leaf157 : List Nat := ([12] ++ (leaf134 ++ (leaf136 ++ (leaf153 ++ []))))
private def leaf158 : List Nat := (leaf152 ++ (leaf156 ++ []))
private def leaf159 : List Nat := ([2] ++ (leaf104 ++ (leaf106 ++ (leaf146 ++ []))))
private def leaf160 : List Nat := ([95] ++ (leaf121 ++ (leaf122 ++ [])))
private def leaf161 : List Nat := (leaf128 ++ (leaf129 ++ (leaf160 ++ [])))
private def leaf162 : List Nat := (leaf147 ++ (leaf157 ++ []))
private def leaf163 : List Nat := ([3] ++ (leaf108 ++ (leaf110 ++ (leaf158 ++ (leaf159 ++ [])))))
private def leaf164 : List Nat := (leaf163 ++ [])
private def leaf165 : List Nat := ([9] ++ ([41] ++ (leaf115 ++ (leaf143 ++ (leaf150 ++ (leaf151 ++ []))))))
private def leaf166 : List Nat := ([4] ++ ([36] ++ (leaf161 ++ (leaf164 ++ []))))
private def leaf167 : List Nat := (leaf148 ++ (leaf162 ++ (leaf165 ++ [])))
private def leaf168 : List Nat := (leaf166 ++ (leaf167 ++ []))
private def leaf169 : List Nat := ([34] ++ ([35] ++ ([39] ++ ([40] ++ (leaf168 ++ [])))))
private def leaf170 : List Nat := ([5] ++ (leaf169 ++ []))
private def leaf171 : List Nat := ([6] ++ (leaf170 ++ []))
private def leaf172 : List Nat := ([7] ++ (leaf149 ++ (leaf171 ++ [])))
private def leaf173 : List Nat := (leaf172 ++ [])
private def leaf174 : List Nat := (leaf173 ++ [])
private def leaf175 : List Nat := ([10] ++ (leaf127 ++ (leaf174 ++ [])))
private def leaf176 : List Nat := ([11] ++ (leaf175 ++ []))
private def leaf177 : List Nat := (leaf176 ++ [])
private def leaf178 : List Nat := ([13] ++ (leaf139 ++ (leaf177 ++ [])))
private def leaf179 : List Nat := ([14] ++ (leaf178 ++ []))
private theorem leafPerm : (List.range 99).Perm leaf179 := by decide +kernel
theorem aggregate (v : Nat → Int)
    (h99 : val v [15,16,17] ≤ v 99)
    (h100 : val v [1,99] ≤ v 100)
    (h101 : val v [18,19] ≤ v 101)
    (h102 : val v [20,21] ≤ v 102)
    (h103 : val v [30,31] ≤ v 103)
    (h104 : val v [103] ≤ v 104)
    (h105 : val v [32,33] ≤ v 105)
    (h106 : val v [105] ≤ v 106)
    (h107 : val v [28,29] ≤ v 107)
    (h108 : val v [42,43] ≤ v 108)
    (h109 : val v [44,45] ≤ v 109)
    (h110 : val v [109] ≤ v 110)
    (h111 : val v [46,47] ≤ v 111)
    (h112 : val v [62,63] ≤ v 112)
    (h113 : val v [112] ≤ v 113)
    (h114 : val v [68,69] ≤ v 114)
    (h115 : val v [114] ≤ v 115)
    (h116 : val v [37,38] ≤ v 116)
    (h117 : val v [48,49] ≤ v 117)
    (h118 : val v [56,57] ≤ v 118)
    (h119 : val v [70,71] ≤ v 119)
    (h120 : val v [119] ≤ v 120)
    (h121 : val v [50,51] ≤ v 121)
    (h122 : val v [58,59] ≤ v 122)
    (h123 : val v [64,65] ≤ v 123)
    (h124 : val v [72,73] ≤ v 124)
    (h125 : val v [76,77] ≤ v 125)
    (h126 : val v [80,81] ≤ v 126)
    (h127 : val v [126] ≤ v 127)
    (h128 : val v [52,53] ≤ v 128)
    (h129 : val v [60,61] ≤ v 129)
    (h130 : val v [66,67] ≤ v 130)
    (h131 : val v [74,75] ≤ v 131)
    (h132 : val v [78,79] ≤ v 132)
    (h133 : val v [85,86] ≤ v 133)
    (h134 : val v [133] ≤ v 134)
    (h135 : val v [87,88] ≤ v 135)
    (h136 : val v [135] ≤ v 136)
    (h137 : val v [89,90] ≤ v 137)
    (h138 : val v [93,94] ≤ v 138)
    (h139 : val v [138] ≤ v 139)
    (h140 : val v [91,92] ≤ v 140)
    (h141 : val v [96] ≤ v 141)
    (h142 : val v [24,25,100] ≤ v 142)
    (h143 : val v [8,113,116,120] ≤ v 143)
    (h144 : val v [0,101,102] ≤ v 144)
    (h145 : val v [22,23,144] ≤ v 145)
    (h146 : val v [107,145] ≤ v 146)
    (h147 : val v [26,27,141] ≤ v 147)
    (h148 : val v [123,125] ≤ v 148)
    (h149 : val v [130,132] ≤ v 149)
    (h150 : val v [124,137] ≤ v 150)
    (h151 : val v [131,140] ≤ v 151)
    (h152 : val v [97,117] ≤ v 152)
    (h153 : val v [82,83,84,142] ≤ v 153)
    (h154 : val v [98,111] ≤ v 154)
    (h155 : val v [118,154] ≤ v 155)
    (h156 : val v [54,55,155] ≤ v 156)
    (h157 : val v [12,134,136,153] ≤ v 157)
    (h158 : val v [152,156] ≤ v 158)
    (h159 : val v [2,104,106,146] ≤ v 159)
    (h160 : val v [95,121,122] ≤ v 160)
    (h161 : val v [128,129,160] ≤ v 161)
    (h162 : val v [147,157] ≤ v 162)
    (h163 : val v [3,108,110,158,159] ≤ v 163)
    (h164 : val v [163] ≤ v 164)
    (h165 : val v [9,41,115,143,150,151] ≤ v 165)
    (h166 : val v [4,36,161,164] ≤ v 166)
    (h167 : val v [148,162,165] ≤ v 167)
    (h168 : val v [166,167] ≤ v 168)
    (h169 : val v [34,35,39,40,168] ≤ v 169)
    (h170 : val v [5,169] ≤ v 170)
    (h171 : val v [6,170] ≤ v 171)
    (h172 : val v [7,149,171] ≤ v 172)
    (h173 : val v [172] ≤ v 173)
    (h174 : val v [173] ≤ v 174)
    (h175 : val v [10,127,174] ≤ v 175)
    (h176 : val v [11,175] ≤ v 176)
    (h177 : val v [176] ≤ v 177)
    (h178 : val v [13,139,177] ≤ v 178)
    (h179 : val v [14,178] ≤ v 179)
    : val v (List.range 99) ≤ v 179 := by
  have p99 : val v leaf99 ≤ v 99 := Int.le_trans (b := val v [15,16,17])
    (merge v (baseLeaf v 15) (merge v (baseLeaf v 16) (merge v (baseLeaf v 17) (emptyLeaf v)))) h99
  have p100 : val v leaf100 ≤ v 100 := Int.le_trans (b := val v [1,99])
    (merge v (baseLeaf v 1) (merge v p99 (emptyLeaf v))) h100
  have p101 : val v leaf101 ≤ v 101 := Int.le_trans (b := val v [18,19])
    (merge v (baseLeaf v 18) (merge v (baseLeaf v 19) (emptyLeaf v))) h101
  have p102 : val v leaf102 ≤ v 102 := Int.le_trans (b := val v [20,21])
    (merge v (baseLeaf v 20) (merge v (baseLeaf v 21) (emptyLeaf v))) h102
  have p103 : val v leaf103 ≤ v 103 := Int.le_trans (b := val v [30,31])
    (merge v (baseLeaf v 30) (merge v (baseLeaf v 31) (emptyLeaf v))) h103
  have p104 : val v leaf104 ≤ v 104 := Int.le_trans (b := val v [103])
    (merge v p103 (emptyLeaf v)) h104
  have p105 : val v leaf105 ≤ v 105 := Int.le_trans (b := val v [32,33])
    (merge v (baseLeaf v 32) (merge v (baseLeaf v 33) (emptyLeaf v))) h105
  have p106 : val v leaf106 ≤ v 106 := Int.le_trans (b := val v [105])
    (merge v p105 (emptyLeaf v)) h106
  have p107 : val v leaf107 ≤ v 107 := Int.le_trans (b := val v [28,29])
    (merge v (baseLeaf v 28) (merge v (baseLeaf v 29) (emptyLeaf v))) h107
  have p108 : val v leaf108 ≤ v 108 := Int.le_trans (b := val v [42,43])
    (merge v (baseLeaf v 42) (merge v (baseLeaf v 43) (emptyLeaf v))) h108
  have p109 : val v leaf109 ≤ v 109 := Int.le_trans (b := val v [44,45])
    (merge v (baseLeaf v 44) (merge v (baseLeaf v 45) (emptyLeaf v))) h109
  have p110 : val v leaf110 ≤ v 110 := Int.le_trans (b := val v [109])
    (merge v p109 (emptyLeaf v)) h110
  have p111 : val v leaf111 ≤ v 111 := Int.le_trans (b := val v [46,47])
    (merge v (baseLeaf v 46) (merge v (baseLeaf v 47) (emptyLeaf v))) h111
  have p112 : val v leaf112 ≤ v 112 := Int.le_trans (b := val v [62,63])
    (merge v (baseLeaf v 62) (merge v (baseLeaf v 63) (emptyLeaf v))) h112
  have p113 : val v leaf113 ≤ v 113 := Int.le_trans (b := val v [112])
    (merge v p112 (emptyLeaf v)) h113
  have p114 : val v leaf114 ≤ v 114 := Int.le_trans (b := val v [68,69])
    (merge v (baseLeaf v 68) (merge v (baseLeaf v 69) (emptyLeaf v))) h114
  have p115 : val v leaf115 ≤ v 115 := Int.le_trans (b := val v [114])
    (merge v p114 (emptyLeaf v)) h115
  have p116 : val v leaf116 ≤ v 116 := Int.le_trans (b := val v [37,38])
    (merge v (baseLeaf v 37) (merge v (baseLeaf v 38) (emptyLeaf v))) h116
  have p117 : val v leaf117 ≤ v 117 := Int.le_trans (b := val v [48,49])
    (merge v (baseLeaf v 48) (merge v (baseLeaf v 49) (emptyLeaf v))) h117
  have p118 : val v leaf118 ≤ v 118 := Int.le_trans (b := val v [56,57])
    (merge v (baseLeaf v 56) (merge v (baseLeaf v 57) (emptyLeaf v))) h118
  have p119 : val v leaf119 ≤ v 119 := Int.le_trans (b := val v [70,71])
    (merge v (baseLeaf v 70) (merge v (baseLeaf v 71) (emptyLeaf v))) h119
  have p120 : val v leaf120 ≤ v 120 := Int.le_trans (b := val v [119])
    (merge v p119 (emptyLeaf v)) h120
  have p121 : val v leaf121 ≤ v 121 := Int.le_trans (b := val v [50,51])
    (merge v (baseLeaf v 50) (merge v (baseLeaf v 51) (emptyLeaf v))) h121
  have p122 : val v leaf122 ≤ v 122 := Int.le_trans (b := val v [58,59])
    (merge v (baseLeaf v 58) (merge v (baseLeaf v 59) (emptyLeaf v))) h122
  have p123 : val v leaf123 ≤ v 123 := Int.le_trans (b := val v [64,65])
    (merge v (baseLeaf v 64) (merge v (baseLeaf v 65) (emptyLeaf v))) h123
  have p124 : val v leaf124 ≤ v 124 := Int.le_trans (b := val v [72,73])
    (merge v (baseLeaf v 72) (merge v (baseLeaf v 73) (emptyLeaf v))) h124
  have p125 : val v leaf125 ≤ v 125 := Int.le_trans (b := val v [76,77])
    (merge v (baseLeaf v 76) (merge v (baseLeaf v 77) (emptyLeaf v))) h125
  have p126 : val v leaf126 ≤ v 126 := Int.le_trans (b := val v [80,81])
    (merge v (baseLeaf v 80) (merge v (baseLeaf v 81) (emptyLeaf v))) h126
  have p127 : val v leaf127 ≤ v 127 := Int.le_trans (b := val v [126])
    (merge v p126 (emptyLeaf v)) h127
  have p128 : val v leaf128 ≤ v 128 := Int.le_trans (b := val v [52,53])
    (merge v (baseLeaf v 52) (merge v (baseLeaf v 53) (emptyLeaf v))) h128
  have p129 : val v leaf129 ≤ v 129 := Int.le_trans (b := val v [60,61])
    (merge v (baseLeaf v 60) (merge v (baseLeaf v 61) (emptyLeaf v))) h129
  have p130 : val v leaf130 ≤ v 130 := Int.le_trans (b := val v [66,67])
    (merge v (baseLeaf v 66) (merge v (baseLeaf v 67) (emptyLeaf v))) h130
  have p131 : val v leaf131 ≤ v 131 := Int.le_trans (b := val v [74,75])
    (merge v (baseLeaf v 74) (merge v (baseLeaf v 75) (emptyLeaf v))) h131
  have p132 : val v leaf132 ≤ v 132 := Int.le_trans (b := val v [78,79])
    (merge v (baseLeaf v 78) (merge v (baseLeaf v 79) (emptyLeaf v))) h132
  have p133 : val v leaf133 ≤ v 133 := Int.le_trans (b := val v [85,86])
    (merge v (baseLeaf v 85) (merge v (baseLeaf v 86) (emptyLeaf v))) h133
  have p134 : val v leaf134 ≤ v 134 := Int.le_trans (b := val v [133])
    (merge v p133 (emptyLeaf v)) h134
  have p135 : val v leaf135 ≤ v 135 := Int.le_trans (b := val v [87,88])
    (merge v (baseLeaf v 87) (merge v (baseLeaf v 88) (emptyLeaf v))) h135
  have p136 : val v leaf136 ≤ v 136 := Int.le_trans (b := val v [135])
    (merge v p135 (emptyLeaf v)) h136
  have p137 : val v leaf137 ≤ v 137 := Int.le_trans (b := val v [89,90])
    (merge v (baseLeaf v 89) (merge v (baseLeaf v 90) (emptyLeaf v))) h137
  have p138 : val v leaf138 ≤ v 138 := Int.le_trans (b := val v [93,94])
    (merge v (baseLeaf v 93) (merge v (baseLeaf v 94) (emptyLeaf v))) h138
  have p139 : val v leaf139 ≤ v 139 := Int.le_trans (b := val v [138])
    (merge v p138 (emptyLeaf v)) h139
  have p140 : val v leaf140 ≤ v 140 := Int.le_trans (b := val v [91,92])
    (merge v (baseLeaf v 91) (merge v (baseLeaf v 92) (emptyLeaf v))) h140
  have p141 : val v leaf141 ≤ v 141 := Int.le_trans (b := val v [96])
    (merge v (baseLeaf v 96) (emptyLeaf v)) h141
  have p142 : val v leaf142 ≤ v 142 := Int.le_trans (b := val v [24,25,100])
    (merge v (baseLeaf v 24) (merge v (baseLeaf v 25) (merge v p100 (emptyLeaf v)))) h142
  have p143 : val v leaf143 ≤ v 143 := Int.le_trans (b := val v [8,113,116,120])
    (merge v (baseLeaf v 8) (merge v p113 (merge v p116 (merge v p120 (emptyLeaf v))))) h143
  have p144 : val v leaf144 ≤ v 144 := Int.le_trans (b := val v [0,101,102])
    (merge v (baseLeaf v 0) (merge v p101 (merge v p102 (emptyLeaf v)))) h144
  have p145 : val v leaf145 ≤ v 145 := Int.le_trans (b := val v [22,23,144])
    (merge v (baseLeaf v 22) (merge v (baseLeaf v 23) (merge v p144 (emptyLeaf v)))) h145
  have p146 : val v leaf146 ≤ v 146 := Int.le_trans (b := val v [107,145])
    (merge v p107 (merge v p145 (emptyLeaf v))) h146
  have p147 : val v leaf147 ≤ v 147 := Int.le_trans (b := val v [26,27,141])
    (merge v (baseLeaf v 26) (merge v (baseLeaf v 27) (merge v p141 (emptyLeaf v)))) h147
  have p148 : val v leaf148 ≤ v 148 := Int.le_trans (b := val v [123,125])
    (merge v p123 (merge v p125 (emptyLeaf v))) h148
  have p149 : val v leaf149 ≤ v 149 := Int.le_trans (b := val v [130,132])
    (merge v p130 (merge v p132 (emptyLeaf v))) h149
  have p150 : val v leaf150 ≤ v 150 := Int.le_trans (b := val v [124,137])
    (merge v p124 (merge v p137 (emptyLeaf v))) h150
  have p151 : val v leaf151 ≤ v 151 := Int.le_trans (b := val v [131,140])
    (merge v p131 (merge v p140 (emptyLeaf v))) h151
  have p152 : val v leaf152 ≤ v 152 := Int.le_trans (b := val v [97,117])
    (merge v (baseLeaf v 97) (merge v p117 (emptyLeaf v))) h152
  have p153 : val v leaf153 ≤ v 153 := Int.le_trans (b := val v [82,83,84,142])
    (merge v (baseLeaf v 82) (merge v (baseLeaf v 83) (merge v (baseLeaf v 84) (merge v p142 (emptyLeaf v))))) h153
  have p154 : val v leaf154 ≤ v 154 := Int.le_trans (b := val v [98,111])
    (merge v (baseLeaf v 98) (merge v p111 (emptyLeaf v))) h154
  have p155 : val v leaf155 ≤ v 155 := Int.le_trans (b := val v [118,154])
    (merge v p118 (merge v p154 (emptyLeaf v))) h155
  have p156 : val v leaf156 ≤ v 156 := Int.le_trans (b := val v [54,55,155])
    (merge v (baseLeaf v 54) (merge v (baseLeaf v 55) (merge v p155 (emptyLeaf v)))) h156
  have p157 : val v leaf157 ≤ v 157 := Int.le_trans (b := val v [12,134,136,153])
    (merge v (baseLeaf v 12) (merge v p134 (merge v p136 (merge v p153 (emptyLeaf v))))) h157
  have p158 : val v leaf158 ≤ v 158 := Int.le_trans (b := val v [152,156])
    (merge v p152 (merge v p156 (emptyLeaf v))) h158
  have p159 : val v leaf159 ≤ v 159 := Int.le_trans (b := val v [2,104,106,146])
    (merge v (baseLeaf v 2) (merge v p104 (merge v p106 (merge v p146 (emptyLeaf v))))) h159
  have p160 : val v leaf160 ≤ v 160 := Int.le_trans (b := val v [95,121,122])
    (merge v (baseLeaf v 95) (merge v p121 (merge v p122 (emptyLeaf v)))) h160
  have p161 : val v leaf161 ≤ v 161 := Int.le_trans (b := val v [128,129,160])
    (merge v p128 (merge v p129 (merge v p160 (emptyLeaf v)))) h161
  have p162 : val v leaf162 ≤ v 162 := Int.le_trans (b := val v [147,157])
    (merge v p147 (merge v p157 (emptyLeaf v))) h162
  have p163 : val v leaf163 ≤ v 163 := Int.le_trans (b := val v [3,108,110,158,159])
    (merge v (baseLeaf v 3) (merge v p108 (merge v p110 (merge v p158 (merge v p159 (emptyLeaf v)))))) h163
  have p164 : val v leaf164 ≤ v 164 := Int.le_trans (b := val v [163])
    (merge v p163 (emptyLeaf v)) h164
  have p165 : val v leaf165 ≤ v 165 := Int.le_trans (b := val v [9,41,115,143,150,151])
    (merge v (baseLeaf v 9) (merge v (baseLeaf v 41) (merge v p115 (merge v p143 (merge v p150 (merge v p151 (emptyLeaf v))))))) h165
  have p166 : val v leaf166 ≤ v 166 := Int.le_trans (b := val v [4,36,161,164])
    (merge v (baseLeaf v 4) (merge v (baseLeaf v 36) (merge v p161 (merge v p164 (emptyLeaf v))))) h166
  have p167 : val v leaf167 ≤ v 167 := Int.le_trans (b := val v [148,162,165])
    (merge v p148 (merge v p162 (merge v p165 (emptyLeaf v)))) h167
  have p168 : val v leaf168 ≤ v 168 := Int.le_trans (b := val v [166,167])
    (merge v p166 (merge v p167 (emptyLeaf v))) h168
  have p169 : val v leaf169 ≤ v 169 := Int.le_trans (b := val v [34,35,39,40,168])
    (merge v (baseLeaf v 34) (merge v (baseLeaf v 35) (merge v (baseLeaf v 39) (merge v (baseLeaf v 40) (merge v p168 (emptyLeaf v)))))) h169
  have p170 : val v leaf170 ≤ v 170 := Int.le_trans (b := val v [5,169])
    (merge v (baseLeaf v 5) (merge v p169 (emptyLeaf v))) h170
  have p171 : val v leaf171 ≤ v 171 := Int.le_trans (b := val v [6,170])
    (merge v (baseLeaf v 6) (merge v p170 (emptyLeaf v))) h171
  have p172 : val v leaf172 ≤ v 172 := Int.le_trans (b := val v [7,149,171])
    (merge v (baseLeaf v 7) (merge v p149 (merge v p171 (emptyLeaf v)))) h172
  have p173 : val v leaf173 ≤ v 173 := Int.le_trans (b := val v [172])
    (merge v p172 (emptyLeaf v)) h173
  have p174 : val v leaf174 ≤ v 174 := Int.le_trans (b := val v [173])
    (merge v p173 (emptyLeaf v)) h174
  have p175 : val v leaf175 ≤ v 175 := Int.le_trans (b := val v [10,127,174])
    (merge v (baseLeaf v 10) (merge v p127 (merge v p174 (emptyLeaf v)))) h175
  have p176 : val v leaf176 ≤ v 176 := Int.le_trans (b := val v [11,175])
    (merge v (baseLeaf v 11) (merge v p175 (emptyLeaf v))) h176
  have p177 : val v leaf177 ≤ v 177 := Int.le_trans (b := val v [176])
    (merge v p176 (emptyLeaf v)) h177
  have p178 : val v leaf178 ≤ v 178 := Int.le_trans (b := val v [13,139,177])
    (merge v (baseLeaf v 13) (merge v p139 (merge v p177 (emptyLeaf v)))) h178
  have p179 : val v leaf179 ≤ v 179 := Int.le_trans (b := val v [14,178])
    (merge v (baseLeaf v 14) (merge v p178 (emptyLeaf v))) h179
  rw [valPerm v leafPerm]; exact p179

end Spin401Assembly
