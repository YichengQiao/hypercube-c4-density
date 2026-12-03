import Std
namespace Spin491Assembly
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

private def leaf83 : List Nat := ([57] ++ [])
private def leaf84 : List Nat := ([15] ++ ([16] ++ []))
private def leaf85 : List Nat := ([17] ++ ([18] ++ ([19] ++ [])))
private def leaf86 : List Nat := ([20] ++ ([21] ++ []))
private def leaf87 : List Nat := (leaf86 ++ [])
private def leaf88 : List Nat := ([22] ++ ([23] ++ []))
private def leaf89 : List Nat := (leaf88 ++ [])
private def leaf90 : List Nat := ([24] ++ ([25] ++ []))
private def leaf91 : List Nat := (leaf90 ++ [])
private def leaf92 : List Nat := ([26] ++ ([27] ++ []))
private def leaf93 : List Nat := ([28] ++ ([29] ++ []))
private def leaf94 : List Nat := (leaf93 ++ [])
private def leaf95 : List Nat := ([30] ++ ([31] ++ []))
private def leaf96 : List Nat := ([32] ++ ([33] ++ []))
private def leaf97 : List Nat := (leaf96 ++ [])
private def leaf98 : List Nat := ([34] ++ ([35] ++ []))
private def leaf99 : List Nat := ([61] ++ ([62] ++ []))
private def leaf100 : List Nat := (leaf99 ++ [])
private def leaf101 : List Nat := ([63] ++ ([64] ++ []))
private def leaf102 : List Nat := (leaf101 ++ [])
private def leaf103 : List Nat := ([43] ++ ([44] ++ []))
private def leaf104 : List Nat := ([49] ++ ([50] ++ []))
private def leaf105 : List Nat := (leaf104 ++ [])
private def leaf106 : List Nat := ([51] ++ ([52] ++ []))
private def leaf107 : List Nat := (leaf106 ++ [])
private def leaf108 : List Nat := ([65] ++ ([66] ++ []))
private def leaf109 : List Nat := ([39] ++ ([40] ++ []))
private def leaf110 : List Nat := ([55] ++ ([56] ++ []))
private def leaf111 : List Nat := ([71] ++ ([72] ++ []))
private def leaf112 : List Nat := (leaf111 ++ [])
private def leaf113 : List Nat := ([73] ++ ([74] ++ []))
private def leaf114 : List Nat := (leaf113 ++ [])
private def leaf115 : List Nat := ([11] ++ (leaf100 ++ (leaf112 ++ (leaf114 ++ []))))
private def leaf116 : List Nat := ([75] ++ ([76] ++ []))
private def leaf117 : List Nat := (leaf116 ++ [])
private def leaf118 : List Nat := ([12] ++ (leaf102 ++ (leaf115 ++ (leaf117 ++ []))))
private def leaf119 : List Nat := ([77] ++ ([78] ++ ([79] ++ (leaf83 ++ []))))
private def leaf120 : List Nat := (leaf119 ++ [])
private def leaf121 : List Nat := ([7] ++ ([42] ++ (leaf94 ++ [])))
private def leaf122 : List Nat := ([41] ++ (leaf120 ++ (leaf121 ++ [])))
private def leaf123 : List Nat := (leaf92 ++ (leaf95 ++ []))
private def leaf124 : List Nat := (leaf109 ++ (leaf110 ++ []))
private def leaf125 : List Nat := ([3] ++ (leaf87 ++ (leaf103 ++ (leaf105 ++ (leaf107 ++ [])))))
private def leaf126 : List Nat := ([82] ++ (leaf98 ++ []))
private def leaf127 : List Nat := (leaf108 ++ (leaf126 ++ []))
private def leaf128 : List Nat := ([58] ++ ([59] ++ ([60] ++ (leaf127 ++ []))))
private def leaf129 : List Nat := ([13] ++ ([68] ++ ([70] ++ (leaf118 ++ []))))
private def leaf130 : List Nat := ([53] ++ ([54] ++ ([80] ++ ([81] ++ []))))
private def leaf131 : List Nat := ([0] ++ (leaf84 ++ (leaf85 ++ (leaf89 ++ (leaf91 ++ (leaf125 ++ []))))))
private def leaf132 : List Nat := ([6] ++ ([37] ++ ([38] ++ (leaf123 ++ (leaf124 ++ [])))))
private def leaf133 : List Nat := ([1] ++ (leaf122 ++ (leaf131 ++ (leaf132 ++ []))))
private def leaf134 : List Nat := ([36] ++ (leaf133 ++ []))
private def leaf135 : List Nat := ([69] ++ (leaf129 ++ (leaf130 ++ [])))
private def leaf136 : List Nat := ([67] ++ (leaf135 ++ []))
private def leaf137 : List Nat := (leaf136 ++ [])
private def leaf138 : List Nat := ([47] ++ ([48] ++ (leaf137 ++ [])))
private def leaf139 : List Nat := ([2] ++ (leaf97 ++ (leaf128 ++ (leaf134 ++ []))))
private def leaf140 : List Nat := ([45] ++ ([46] ++ (leaf138 ++ (leaf139 ++ []))))
private def leaf141 : List Nat := ([4] ++ (leaf140 ++ []))
private def leaf142 : List Nat := ([5] ++ (leaf141 ++ []))
private def leaf143 : List Nat := (leaf142 ++ [])
private def leaf144 : List Nat := ([8] ++ (leaf143 ++ []))
private def leaf145 : List Nat := ([9] ++ (leaf144 ++ []))
private def leaf146 : List Nat := ([10] ++ (leaf145 ++ []))
private def leaf147 : List Nat := (leaf146 ++ [])
private def leaf148 : List Nat := ([14] ++ (leaf147 ++ []))
private theorem leafPerm : (List.range 83).Perm leaf148 := by decide +kernel
theorem aggregate (v : Nat → Int)
    (h83 : val v [57] ≤ v 83)
    (h84 : val v [15,16] ≤ v 84)
    (h85 : val v [17,18,19] ≤ v 85)
    (h86 : val v [20,21] ≤ v 86)
    (h87 : val v [86] ≤ v 87)
    (h88 : val v [22,23] ≤ v 88)
    (h89 : val v [88] ≤ v 89)
    (h90 : val v [24,25] ≤ v 90)
    (h91 : val v [90] ≤ v 91)
    (h92 : val v [26,27] ≤ v 92)
    (h93 : val v [28,29] ≤ v 93)
    (h94 : val v [93] ≤ v 94)
    (h95 : val v [30,31] ≤ v 95)
    (h96 : val v [32,33] ≤ v 96)
    (h97 : val v [96] ≤ v 97)
    (h98 : val v [34,35] ≤ v 98)
    (h99 : val v [61,62] ≤ v 99)
    (h100 : val v [99] ≤ v 100)
    (h101 : val v [63,64] ≤ v 101)
    (h102 : val v [101] ≤ v 102)
    (h103 : val v [43,44] ≤ v 103)
    (h104 : val v [49,50] ≤ v 104)
    (h105 : val v [104] ≤ v 105)
    (h106 : val v [51,52] ≤ v 106)
    (h107 : val v [106] ≤ v 107)
    (h108 : val v [65,66] ≤ v 108)
    (h109 : val v [39,40] ≤ v 109)
    (h110 : val v [55,56] ≤ v 110)
    (h111 : val v [71,72] ≤ v 111)
    (h112 : val v [111] ≤ v 112)
    (h113 : val v [73,74] ≤ v 113)
    (h114 : val v [113] ≤ v 114)
    (h115 : val v [11,100,112,114] ≤ v 115)
    (h116 : val v [75,76] ≤ v 116)
    (h117 : val v [116] ≤ v 117)
    (h118 : val v [12,102,115,117] ≤ v 118)
    (h119 : val v [77,78,79,83] ≤ v 119)
    (h120 : val v [119] ≤ v 120)
    (h121 : val v [7,42,94] ≤ v 121)
    (h122 : val v [41,120,121] ≤ v 122)
    (h123 : val v [92,95] ≤ v 123)
    (h124 : val v [109,110] ≤ v 124)
    (h125 : val v [3,87,103,105,107] ≤ v 125)
    (h126 : val v [82,98] ≤ v 126)
    (h127 : val v [108,126] ≤ v 127)
    (h128 : val v [58,59,60,127] ≤ v 128)
    (h129 : val v [13,68,70,118] ≤ v 129)
    (h130 : val v [53,54,80,81] ≤ v 130)
    (h131 : val v [0,84,85,89,91,125] ≤ v 131)
    (h132 : val v [6,37,38,123,124] ≤ v 132)
    (h133 : val v [1,122,131,132] ≤ v 133)
    (h134 : val v [36,133] ≤ v 134)
    (h135 : val v [69,129,130] ≤ v 135)
    (h136 : val v [67,135] ≤ v 136)
    (h137 : val v [136] ≤ v 137)
    (h138 : val v [47,48,137] ≤ v 138)
    (h139 : val v [2,97,128,134] ≤ v 139)
    (h140 : val v [45,46,138,139] ≤ v 140)
    (h141 : val v [4,140] ≤ v 141)
    (h142 : val v [5,141] ≤ v 142)
    (h143 : val v [142] ≤ v 143)
    (h144 : val v [8,143] ≤ v 144)
    (h145 : val v [9,144] ≤ v 145)
    (h146 : val v [10,145] ≤ v 146)
    (h147 : val v [146] ≤ v 147)
    (h148 : val v [14,147] ≤ v 148)
    : val v (List.range 83) ≤ v 148 := by
  have p83 : val v leaf83 ≤ v 83 := Int.le_trans (b := val v [57])
    (merge v (baseLeaf v 57) (emptyLeaf v)) h83
  have p84 : val v leaf84 ≤ v 84 := Int.le_trans (b := val v [15,16])
    (merge v (baseLeaf v 15) (merge v (baseLeaf v 16) (emptyLeaf v))) h84
  have p85 : val v leaf85 ≤ v 85 := Int.le_trans (b := val v [17,18,19])
    (merge v (baseLeaf v 17) (merge v (baseLeaf v 18) (merge v (baseLeaf v 19) (emptyLeaf v)))) h85
  have p86 : val v leaf86 ≤ v 86 := Int.le_trans (b := val v [20,21])
    (merge v (baseLeaf v 20) (merge v (baseLeaf v 21) (emptyLeaf v))) h86
  have p87 : val v leaf87 ≤ v 87 := Int.le_trans (b := val v [86])
    (merge v p86 (emptyLeaf v)) h87
  have p88 : val v leaf88 ≤ v 88 := Int.le_trans (b := val v [22,23])
    (merge v (baseLeaf v 22) (merge v (baseLeaf v 23) (emptyLeaf v))) h88
  have p89 : val v leaf89 ≤ v 89 := Int.le_trans (b := val v [88])
    (merge v p88 (emptyLeaf v)) h89
  have p90 : val v leaf90 ≤ v 90 := Int.le_trans (b := val v [24,25])
    (merge v (baseLeaf v 24) (merge v (baseLeaf v 25) (emptyLeaf v))) h90
  have p91 : val v leaf91 ≤ v 91 := Int.le_trans (b := val v [90])
    (merge v p90 (emptyLeaf v)) h91
  have p92 : val v leaf92 ≤ v 92 := Int.le_trans (b := val v [26,27])
    (merge v (baseLeaf v 26) (merge v (baseLeaf v 27) (emptyLeaf v))) h92
  have p93 : val v leaf93 ≤ v 93 := Int.le_trans (b := val v [28,29])
    (merge v (baseLeaf v 28) (merge v (baseLeaf v 29) (emptyLeaf v))) h93
  have p94 : val v leaf94 ≤ v 94 := Int.le_trans (b := val v [93])
    (merge v p93 (emptyLeaf v)) h94
  have p95 : val v leaf95 ≤ v 95 := Int.le_trans (b := val v [30,31])
    (merge v (baseLeaf v 30) (merge v (baseLeaf v 31) (emptyLeaf v))) h95
  have p96 : val v leaf96 ≤ v 96 := Int.le_trans (b := val v [32,33])
    (merge v (baseLeaf v 32) (merge v (baseLeaf v 33) (emptyLeaf v))) h96
  have p97 : val v leaf97 ≤ v 97 := Int.le_trans (b := val v [96])
    (merge v p96 (emptyLeaf v)) h97
  have p98 : val v leaf98 ≤ v 98 := Int.le_trans (b := val v [34,35])
    (merge v (baseLeaf v 34) (merge v (baseLeaf v 35) (emptyLeaf v))) h98
  have p99 : val v leaf99 ≤ v 99 := Int.le_trans (b := val v [61,62])
    (merge v (baseLeaf v 61) (merge v (baseLeaf v 62) (emptyLeaf v))) h99
  have p100 : val v leaf100 ≤ v 100 := Int.le_trans (b := val v [99])
    (merge v p99 (emptyLeaf v)) h100
  have p101 : val v leaf101 ≤ v 101 := Int.le_trans (b := val v [63,64])
    (merge v (baseLeaf v 63) (merge v (baseLeaf v 64) (emptyLeaf v))) h101
  have p102 : val v leaf102 ≤ v 102 := Int.le_trans (b := val v [101])
    (merge v p101 (emptyLeaf v)) h102
  have p103 : val v leaf103 ≤ v 103 := Int.le_trans (b := val v [43,44])
    (merge v (baseLeaf v 43) (merge v (baseLeaf v 44) (emptyLeaf v))) h103
  have p104 : val v leaf104 ≤ v 104 := Int.le_trans (b := val v [49,50])
    (merge v (baseLeaf v 49) (merge v (baseLeaf v 50) (emptyLeaf v))) h104
  have p105 : val v leaf105 ≤ v 105 := Int.le_trans (b := val v [104])
    (merge v p104 (emptyLeaf v)) h105
  have p106 : val v leaf106 ≤ v 106 := Int.le_trans (b := val v [51,52])
    (merge v (baseLeaf v 51) (merge v (baseLeaf v 52) (emptyLeaf v))) h106
  have p107 : val v leaf107 ≤ v 107 := Int.le_trans (b := val v [106])
    (merge v p106 (emptyLeaf v)) h107
  have p108 : val v leaf108 ≤ v 108 := Int.le_trans (b := val v [65,66])
    (merge v (baseLeaf v 65) (merge v (baseLeaf v 66) (emptyLeaf v))) h108
  have p109 : val v leaf109 ≤ v 109 := Int.le_trans (b := val v [39,40])
    (merge v (baseLeaf v 39) (merge v (baseLeaf v 40) (emptyLeaf v))) h109
  have p110 : val v leaf110 ≤ v 110 := Int.le_trans (b := val v [55,56])
    (merge v (baseLeaf v 55) (merge v (baseLeaf v 56) (emptyLeaf v))) h110
  have p111 : val v leaf111 ≤ v 111 := Int.le_trans (b := val v [71,72])
    (merge v (baseLeaf v 71) (merge v (baseLeaf v 72) (emptyLeaf v))) h111
  have p112 : val v leaf112 ≤ v 112 := Int.le_trans (b := val v [111])
    (merge v p111 (emptyLeaf v)) h112
  have p113 : val v leaf113 ≤ v 113 := Int.le_trans (b := val v [73,74])
    (merge v (baseLeaf v 73) (merge v (baseLeaf v 74) (emptyLeaf v))) h113
  have p114 : val v leaf114 ≤ v 114 := Int.le_trans (b := val v [113])
    (merge v p113 (emptyLeaf v)) h114
  have p115 : val v leaf115 ≤ v 115 := Int.le_trans (b := val v [11,100,112,114])
    (merge v (baseLeaf v 11) (merge v p100 (merge v p112 (merge v p114 (emptyLeaf v))))) h115
  have p116 : val v leaf116 ≤ v 116 := Int.le_trans (b := val v [75,76])
    (merge v (baseLeaf v 75) (merge v (baseLeaf v 76) (emptyLeaf v))) h116
  have p117 : val v leaf117 ≤ v 117 := Int.le_trans (b := val v [116])
    (merge v p116 (emptyLeaf v)) h117
  have p118 : val v leaf118 ≤ v 118 := Int.le_trans (b := val v [12,102,115,117])
    (merge v (baseLeaf v 12) (merge v p102 (merge v p115 (merge v p117 (emptyLeaf v))))) h118
  have p119 : val v leaf119 ≤ v 119 := Int.le_trans (b := val v [77,78,79,83])
    (merge v (baseLeaf v 77) (merge v (baseLeaf v 78) (merge v (baseLeaf v 79) (merge v p83 (emptyLeaf v))))) h119
  have p120 : val v leaf120 ≤ v 120 := Int.le_trans (b := val v [119])
    (merge v p119 (emptyLeaf v)) h120
  have p121 : val v leaf121 ≤ v 121 := Int.le_trans (b := val v [7,42,94])
    (merge v (baseLeaf v 7) (merge v (baseLeaf v 42) (merge v p94 (emptyLeaf v)))) h121
  have p122 : val v leaf122 ≤ v 122 := Int.le_trans (b := val v [41,120,121])
    (merge v (baseLeaf v 41) (merge v p120 (merge v p121 (emptyLeaf v)))) h122
  have p123 : val v leaf123 ≤ v 123 := Int.le_trans (b := val v [92,95])
    (merge v p92 (merge v p95 (emptyLeaf v))) h123
  have p124 : val v leaf124 ≤ v 124 := Int.le_trans (b := val v [109,110])
    (merge v p109 (merge v p110 (emptyLeaf v))) h124
  have p125 : val v leaf125 ≤ v 125 := Int.le_trans (b := val v [3,87,103,105,107])
    (merge v (baseLeaf v 3) (merge v p87 (merge v p103 (merge v p105 (merge v p107 (emptyLeaf v)))))) h125
  have p126 : val v leaf126 ≤ v 126 := Int.le_trans (b := val v [82,98])
    (merge v (baseLeaf v 82) (merge v p98 (emptyLeaf v))) h126
  have p127 : val v leaf127 ≤ v 127 := Int.le_trans (b := val v [108,126])
    (merge v p108 (merge v p126 (emptyLeaf v))) h127
  have p128 : val v leaf128 ≤ v 128 := Int.le_trans (b := val v [58,59,60,127])
    (merge v (baseLeaf v 58) (merge v (baseLeaf v 59) (merge v (baseLeaf v 60) (merge v p127 (emptyLeaf v))))) h128
  have p129 : val v leaf129 ≤ v 129 := Int.le_trans (b := val v [13,68,70,118])
    (merge v (baseLeaf v 13) (merge v (baseLeaf v 68) (merge v (baseLeaf v 70) (merge v p118 (emptyLeaf v))))) h129
  have p130 : val v leaf130 ≤ v 130 := Int.le_trans (b := val v [53,54,80,81])
    (merge v (baseLeaf v 53) (merge v (baseLeaf v 54) (merge v (baseLeaf v 80) (merge v (baseLeaf v 81) (emptyLeaf v))))) h130
  have p131 : val v leaf131 ≤ v 131 := Int.le_trans (b := val v [0,84,85,89,91,125])
    (merge v (baseLeaf v 0) (merge v p84 (merge v p85 (merge v p89 (merge v p91 (merge v p125 (emptyLeaf v))))))) h131
  have p132 : val v leaf132 ≤ v 132 := Int.le_trans (b := val v [6,37,38,123,124])
    (merge v (baseLeaf v 6) (merge v (baseLeaf v 37) (merge v (baseLeaf v 38) (merge v p123 (merge v p124 (emptyLeaf v)))))) h132
  have p133 : val v leaf133 ≤ v 133 := Int.le_trans (b := val v [1,122,131,132])
    (merge v (baseLeaf v 1) (merge v p122 (merge v p131 (merge v p132 (emptyLeaf v))))) h133
  have p134 : val v leaf134 ≤ v 134 := Int.le_trans (b := val v [36,133])
    (merge v (baseLeaf v 36) (merge v p133 (emptyLeaf v))) h134
  have p135 : val v leaf135 ≤ v 135 := Int.le_trans (b := val v [69,129,130])
    (merge v (baseLeaf v 69) (merge v p129 (merge v p130 (emptyLeaf v)))) h135
  have p136 : val v leaf136 ≤ v 136 := Int.le_trans (b := val v [67,135])
    (merge v (baseLeaf v 67) (merge v p135 (emptyLeaf v))) h136
  have p137 : val v leaf137 ≤ v 137 := Int.le_trans (b := val v [136])
    (merge v p136 (emptyLeaf v)) h137
  have p138 : val v leaf138 ≤ v 138 := Int.le_trans (b := val v [47,48,137])
    (merge v (baseLeaf v 47) (merge v (baseLeaf v 48) (merge v p137 (emptyLeaf v)))) h138
  have p139 : val v leaf139 ≤ v 139 := Int.le_trans (b := val v [2,97,128,134])
    (merge v (baseLeaf v 2) (merge v p97 (merge v p128 (merge v p134 (emptyLeaf v))))) h139
  have p140 : val v leaf140 ≤ v 140 := Int.le_trans (b := val v [45,46,138,139])
    (merge v (baseLeaf v 45) (merge v (baseLeaf v 46) (merge v p138 (merge v p139 (emptyLeaf v))))) h140
  have p141 : val v leaf141 ≤ v 141 := Int.le_trans (b := val v [4,140])
    (merge v (baseLeaf v 4) (merge v p140 (emptyLeaf v))) h141
  have p142 : val v leaf142 ≤ v 142 := Int.le_trans (b := val v [5,141])
    (merge v (baseLeaf v 5) (merge v p141 (emptyLeaf v))) h142
  have p143 : val v leaf143 ≤ v 143 := Int.le_trans (b := val v [142])
    (merge v p142 (emptyLeaf v)) h143
  have p144 : val v leaf144 ≤ v 144 := Int.le_trans (b := val v [8,143])
    (merge v (baseLeaf v 8) (merge v p143 (emptyLeaf v))) h144
  have p145 : val v leaf145 ≤ v 145 := Int.le_trans (b := val v [9,144])
    (merge v (baseLeaf v 9) (merge v p144 (emptyLeaf v))) h145
  have p146 : val v leaf146 ≤ v 146 := Int.le_trans (b := val v [10,145])
    (merge v (baseLeaf v 10) (merge v p145 (emptyLeaf v))) h146
  have p147 : val v leaf147 ≤ v 147 := Int.le_trans (b := val v [146])
    (merge v p146 (emptyLeaf v)) h147
  have p148 : val v leaf148 ≤ v 148 := Int.le_trans (b := val v [14,147])
    (merge v (baseLeaf v 14) (merge v p147 (emptyLeaf v))) h148
  rw [valPerm v leafPerm]; exact p148

end Spin491Assembly
