import Std
namespace Atlas69
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
-- Each mask marks both endpoints incident with the corresponding selected edge.
def lo : Array Nat := #[0x55555555555555555555555555555555, 0x33333333333333333333333333333333, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xffff0000ffff0000ffff0000ffff, 0xffffffff00000000ffffffff, 0xffffffffffffffff]
def swap (w i : Nat) : Nat :=
  let s := 2^i
  ((w &&& lo[i]!) <<< s) ||| ((w >>> s) &&& lo[i]!)
def pop (w : Nat) : Nat :=
  (List.range 7).foldl (fun v i => (v &&& lo[i]!) + ((v >>> (2^i)) &&& lo[i]!)) w
def oddFaces (words : Array Nat) : Bool :=
  (List.range 7).all fun i => (List.range i).all fun j =>
    (words[i]! ^^^ swap words[i]! j ^^^ words[j]! ^^^ swap words[j]! i) == 2^128-1
def test (G : Array Nat) (counts : Array Nat) : Bool :=
  G.size == 7 && counts.size == 7 && counts[6]! == 52 && counts.toList.sum == 300 &&
  ((List.range 7).all fun i => G[i]! < 2^128 && swap G[i]! i == G[i]! && pop G[i]! == 2*counts[i]!) && oddFaces G
def g0 : Array Nat := #[0xc0fffccf03033fff3fc3cf33fcfcf3c, 0xaf5a5aff5af5ff5a50afffa0f50a05ff, 0x22ffaa99ff449955dd77cceeeebb7733, 0x5757b7b7eaeaededafafd0d0f5f50b0b, 0xf8e7f8e7e71fe71f1f9f1f9ff9f8f9f8, 0xfdbf1db8fdbf1db8e247fbdfe247fbdf, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q0 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e0 : test g0 q0 = true := by decide
def g1 : Array Nat := #[0xc0fffc0f03c33fcf3fc3cff3fc3cf3f, 0xaf5a5af55affff5f50afffaaf50005fa, 0x22ffaa11ffcc99bbdd77cc66ee3377dd, 0x5757bfbfe2e2e3e3afafd8d8fdfd0505, 0xf8eff8efe719e7191f971f97f9fef9fe, 0xfdb71dbefdb71dbee24ffbd9e24ffbd9, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q1 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e1 : test g1 q1 = true := by decide
def g2 : Array Nat := #[0xc0ffcfcf3003f3cf3fc3fc33cffc3ff, 0xaf5a5faf5fa5f5ff50affaf0f05a0f5a, 0x22ffbb88ee55ee33dd77ddffffaa0055, 0x5757a6a6fbfb9b9bafafc1c1e4e47d7d, 0xf9f7f9f7e17ee17e1e8f1e8fff99ff99, 0xfcaf1bd9fcaf1bd9e357fdbee357fdbe, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q2 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e2 : test g2 q2 = true := by decide
def g3 : Array Nat := #[0xc0ffcf0f30c3f3ff3fc3fcf3cf3c3fc, 0xaf5a5fa55faff5fa50affafaf0500f5f, 0x22ffbb00eeddeedddd77dd77ff2200bb, 0x5757aeaef3f39595afafc9c9ecec7373, 0xf9fff9ffe178e1781e871e87ff9fff9f, 0xfca71bdffca71bdfe35ffdb8e35ffdb8, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q3 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e3 : test g3 q3 = true := by decide
def g4 : Array Nat := #[0xf3cfcfff3033f3cf0cf3fc03cfcc3ff, 0xaa0f5faa5fa0f5ff55fafaf5f05f0f5a, 0x33ffbb99ee44ee33cc77ddeeffbb0055, 0x4747a7a7fafa9b9bbfbfc0c0e5e57d7d, 0xf8e7f8e7e17fe17f1f9f1f9fff98ff98, 0xfdbf1bd8fdbf1bd8e247fdbfe247fdbf, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q4 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e4 : test g4 q4 = true := by decide
def g5 : Array Nat := #[0xf3cfcf3f30f3f3ff0cf3fcc3cf0c3fc, 0xaa0f5fa05faaf5fa55fafafff0550f5f, 0x33ffbb11eecceeddcc77dd66ff3300bb, 0x4747afaff2f29595bfbfc8c8eded7373, 0xf8eff8efe179e1791f971f97ff9eff9e, 0xfdb71bdefdb71bdee24ffdb9e24ffdb9, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q5 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e5 : test g5 q5 = true := by decide
def g6 : Array Nat := #[0xf3cffcff03333fff0cf3cf03fcccf3c, 0xaa0f5afa5af0ff5a55faffa5f50f05ff, 0x33ffaa88ff559955cc77ccffeeaa7733, 0x4747b6b6ebebededbfbfd1d1f4f40b0b, 0xf9f7f9f7e71ee71e1e8f1e8ff9f9f9f9, 0xfcaf1db9fcaf1db9e357fbdee357fbde, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q6 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e6 : test g6 q6 = true := by decide
def g7 : Array Nat := #[0xf3cffc3f03f33fcf0cf3cfc3fc0cf3f, 0xaa0f5af05afaff5f55faffaff50505fa, 0x33ffaa00ffdd99bbcc77cc77ee2277dd, 0x4747bebee3e3e3e3bfbfd9d9fcfc0505, 0xf9fff9ffe718e7181e871e87f9fff9ff, 0xfca71dbffca71dbfe35ffbd8e35ffbd8, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q7 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e7 : test g7 q7 = true := by decide
def g8 : Array Nat := #[0xcf3cf0f03c3f3cff3cffcf3fc3c3ff, 0xa5faffa55afff5ff5a0f5afaf5000f5a, 0xaa77ccffffcc113355ffaa88ee33ff55, 0xdfdfd1d1e2e26b6b2727b6b6fdfd8d8d, 0x7e8f7e8fef99ef9999f799f7f17ef17e, 0xf5379bdef5379bdeeacf7db9eacf7db9, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q8 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e8 : test g8 q8 = true := by decide
def g9 : Array Nat := #[0xcf3fccf30033fcff3cfcf33cffcf3f, 0xa5fafaff5fa5ff5f5a0f5fa0f05a05fa, 0xaa77dd66ee5566bb55ffbb11ffaa88dd, 0xdfdfc8c8fbfb13132727afafe4e4f5f5, 0x7f977f97e9fee9fe98ef98eff719f719, 0xf42f9db9f42f9db9ebd77bdeebd77bde, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q9 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e9 : test g9 q9 = true := by decide
def g10 : Array Nat := #[0x3fc3fc3f30f33fffc0ffcfc3cf0cf3c, 0xa0affaf05faaff5a5f5a5faff05505ff, 0xbb77ddffeecc665544ffbb88ff338833, 0xcfcfc1c1f2f21d1d3737a6a6ededfbfb, 0x7e8f7e8fe9f9e9f999f799f7f71ef71e, 0xf5379dbef5379dbeeacf7bd9eacf7bd9, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q10 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e10 : test g10 q10 = true := by decide
def g11 : Array Nat := #[0x3fc3cfff0333f3ffc0fffc03fccc3fc, 0xa0afffaa5af0f5fa5f5a5af5f50f0f5f, 0xbb77cc66ff5511dd44ffaa11eeaaffbb, 0xcfcfd8d8ebeb65653737bfbff4f48383, 0x7f977f97ef9eef9e98ef98eff179f179, 0xf42f9bd9f42f9bd9ebd77dbeebd77dbe, 0xfff8e77f1ffffee7fff8e77f1ffffee7]
def q11 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e11 : test g11 q11 = true := by decide
def g12 : Array Nat := #[0x33f0fc0fccffcfc3cf33f3f3f30f0cfc, 0xf5aaf55f055fafff5ffa0afafa55fa0, 0x55ff77ccaa6677ccbb99ee22ddff11bb, 0xd8d8fbfb47479d9d3e3e65653e3efafa, 0xe33fe33f9bbe9bbe7dd97dd9fcc7fcc7, 0xff9f78e1ff9f78e1817eff9f817eff9f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q12 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e12 : test g12 q12 = true := by decide
def g13 : Array Nat := #[0x33f0f0cfc03fccffcf33ff33ffcf0fc0, 0xf5aa5f5faf5ffa5f5ffaa0fa5055afa, 0x55ffff4422ee99aabb9966aa5577ffdd, 0xd8d87373cfcf7b7b3e3eededb6b61c1c, 0xebbfebbf9dd69dd675597559faaffaaf, 0xf71f7e89f71f7e8989fef9f789fef9f7, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q13 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e13 : test g13 q13 = true := by decide
def g14 : Array Nat := #[0x33f0cc0ffcfffcf3cf33c3f3c30f3fcc, 0xf5aff55a055afaff5fff0afffa50af0, 0x55ff66ccbb6677ddbb99ff22ccff11aa, 0xd8d8ebeb57579c9c3e3e75752e2efbfb, 0xf33ff33f9aae9aae6dd96dd9fdd7fdd7, 0xef9f79f1ef9f79f1917efe8f917efe8f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q14 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e14 : test g14 q14 = true := by decide
def g15 : Array Nat := #[0x33f3f0c3c03fccfccf30ff3fffcf0fc3, 0xf5fa5fffaf5ffa0f5faaa05a5055aff, 0x55eeff3322ee99bbbb8866dd5577ffcc, 0xd9d97474cfcf7a7a3f3feaeab6b61d1d, 0xebb9ebb99dd79dd7755f755ffaaefaae, 0xf71e7e8ff71e7e8f89fff9f189fff9f1, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q15 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e15 : test g15 q15 = true := by decide
def g16 : Array Nat := #[0x33f3cc03fcfffcf0cf30c3ffc30f3fcf, 0xf5fff5fa055afaaf5faf0a5ffa50af5, 0x55ee66bbbb6677ccbb88ff55ccff11bb, 0xd9d9ecec57579d9d3f3f72722e2efafa, 0xf339f3399aaf9aaf6ddf6ddffdd6fdd6, 0xef9e79f7ef9e79f7917ffe89917ffe89, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q16 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e16 : test g16 q16 = true := by decide
def g17 : Array Nat := #[0x33fcfc03c303cfcfcf3ff3fffcf30cf0, 0xf50af5fffaffaf5f5f5a0a5a05f5faa, 0x558877bbcc7777bbbbeeee55bbee11cc, 0xdfdffcfc26269a9a393962625f5ffdfd, 0xe33fe33f9dde9dde7dd97dd9faa7faa7, 0xf9ff78e1f9ff78e1871eff9f871eff9f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q17 : Array Nat := #[40, 40, 40, 40, 44, 44, 52]
theorem e17 : test g17 q17 = true := by decide
def g18 : Array Nat := #[0xc0ff30cfcc03f3ff3fc3cf33fffc3fc, 0xaf5a5faf5ff5f5fa50aff050faaa0f5f, 0x22ffeeddbb11eedddd77ff22dd6600bb, 0x5757f3f3bebe9595afafececd9d97373, 0xfca7fca71bcf1bcfe35fe35ffda8fda8, 0xf9efe178f9efe1781e97ff9f1e97ff9f, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q18 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e18 : test g18 q18 = true := by decide
def g19 : Array Nat := #[0xc0ff300fccc3f3cf3fc3cff3ff3c3ff, 0xaf5a5fa55ffff5ff50aff05afaa00f5a, 0x22ffee55bb99ee33dd77ffaaddee0055, 0x5757fbfbb6b69b9bafafe4e4d1d17d7d, 0xfcaffcaf1bc91bc9e357e357fdaefdae, 0xf9e7e17ef9e7e17e1e9fff991e9fff99, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q19 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e19 : test g19 q19 = true := by decide
def g20 : Array Nat := #[0xc0ff33cfcc00ffff3fc3cc33ffff33c, 0xaf5a5fff5ff5a55a50aff000faaa5fff, 0x22ffeeccbb11ffaadd77ff33dd6611cc, 0x5757e3e3bebef5f5afaffcfcd9d91313, 0xfcb7fcb70bbf0bbfe34fe34fedd8edd8, 0xf9eff118f9eff1181e97efff1e97efff, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q20 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e20 : test g20 q20 = true := by decide
def g21 : Array Nat := #[0xc0ff330fccc0ffcf3fc3ccf3ff3f33f, 0xaf5a5ff55fffa55f50aff00afaa05ffa, 0x22ffee44bb99ff44dd77ffbbddee1122, 0x5757ebebb6b6fbfbafaff4f4d1d11d1d, 0xfcbffcbf0bb90bb9e347e347eddeedde, 0xf9e7f11ef9e7f11e1e9feff91e9feff9, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q21 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e21 : test g21 q21 = true := by decide
def g22 : Array Nat := #[0xc0ff03cffc03ffcf3fc3fc33cffc33f, 0xaf5a5aff5af5f55f50aff500ffaa0ffa, 0x22ffffccaa1111bbdd77ee33cc66ffdd, 0x5757e2e2bfbfebebafaffdfdd8d80d0d, 0xfdb7fdb715be15bee24fe24ff3d9f3d9, 0xf8efef19f8efef191f97f1fe1f97f1fe, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q22 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e22 : test g22 q22 = true := by decide
def g23 : Array Nat := #[0xccff3003cc03ffcf33c3cffffffc33f, 0xaffa5fa5fff5f55f500ff05a5aaa0ffa, 0x2277ee5533eeeebbddffffaa559900dd, 0xd7d7fbfbcece1b1b2f2fe4e4a9a9fdfd, 0xfc2ffc2f9bb19bb1e3d7e3d77dd67dd6, 0x799fe1fe799fe1fe9ee7ff199ee7ff19, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q23 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e23 : test g23 q23 = true := by decide
def g24 : Array Nat := #[0xf3cf03fffc33ffcf0cf3fc03cfcc33f, 0xaa0f5afa5af0f55f55faf505ffaf0ffa, 0x33ffffddaa0011bbcc77ee22cc77ffdd, 0x4747e3e3bebeebebbfbffcfcd9d90d0d, 0xfca7fca715bf15bfe35fe35ff3d8f3d8, 0xf9ffef18f9ffef181e87f1ff1e87f1ff, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q24 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e24 : test g24 q24 = true := by decide
def g25 : Array Nat := #[0xf3cf33ffcc30ffff0cf3cc03ffcf33c, 0xaa0f5ffa5ff0a55a55faf005faaf5fff, 0x33ffeeddbb00ffaacc77ff22dd7711cc, 0x4747e2e2bfbff5f5bfbffdfdd8d81313, 0xfda7fda70bbe0bbee25fe25fedd9edd9, 0xf8fff119f8fff1191f87effe1f87effe, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q25 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e25 : test g25 q25 = true := by decide
def g26 : Array Nat := #[0xf3cf333fccf0ffcf0cf3ccc3ff0f33f, 0xaa0f5ff05ffaa55f55faf00ffaa55ffa, 0x33ffee55bb88ff44cc77ffaaddff1122, 0x4747eaeab7b7fbfbbfbff5f5d0d01d1d, 0xfdaffdaf0bb80bb8e257e257eddfeddf, 0xf8f7f11ff8f7f11f1f8feff81f8feff8, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q26 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e26 : test g26 q26 = true := by decide
def g27 : Array Nat := #[0xf3cf30ffcf3333ff0cf3cf03fcccffc, 0xaa0f5faa5fa0fffa55faf055faff055f, 0x33ffeeccbb1166ddcc77ff33dd6688bb, 0x4747f2f2afaf9d9dbfbfededc8c87b7b, 0xfdb7fdb713de13dee24fe24ff5b9f5b9, 0xf8efe979f8efe9791f97f79e1f97f79e, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q27 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e27 : test g27 q27 = true := by decide
def g28 : Array Nat := #[0xf3cf30ffcc33f3ff0cf3cf03ffcc3fc, 0xaa0f5faa5ff0f5fa55faf055faaf0f5f, 0x33ffeeccbb00eeddcc77ff33dd7700bb, 0x4747f2f2bfbf9595bfbfededd8d87373, 0xfdb7fdb71bce1bcee24fe24ffda9fda9, 0xf8ffe179f8ffe1791f87ff9e1f87ff9e, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q28 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e28 : test g28 q28 = true := by decide
def g29 : Array Nat := #[0xffcf0333ff3333ff00f3fccfccccffc, 0xaaaf5af0faa0fffa555af50f5fff055f, 0x3377ff5522ee99ddccffeeaa449977bb, 0xc7c7ebebdede6d6d3f3ff4f4b9b98b8b, 0xfc2ffc2f9dd19dd1e3d7e3d77bb67bb6, 0x799fe79e799fe79e9ee7f9799ee7f979, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q29 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e29 : test g29 q29 = true := by decide
def g30 : Array Nat := #[0x3fcf303fccf3f3ffc0f3cfc3ff0c3fc, 0xa0af5fa05ffaf5fa5f5af05ffaa50f5f, 0x4477eebbbb77eeddbbffff44dd0000bb, 0x3f3ff5f5b8b89595c7c7eaeadfdf7373, 0xfacffacf1bc91bc9e537e537fdaefdae, 0xff87e17eff87e17e18ffff9918ffff99, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q30 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e30 : test g30 q30 = true := by decide
def g31 : Array Nat := #[0x3fcf303fcff333ffc0f3cfc3fc0cffc, 0xa0af5fa05faafffa5f5af05ffaf5055f, 0x4477eebbbb6666ddbbffff44dd1188bb, 0x3f3ff5f5a8a89d9dc7c7eaeacfcf7b7b, 0xfacffacf13d913d9e537e537f5bef5be, 0xff97e97eff97e97e18eff79918eff799, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q31 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e31 : test g31 q31 = true := by decide
def g32 : Array Nat := #[0x3fcf33ffcc30ffcfc0f3cc03ffcf33f, 0xa0af5ffa5ff0a55f5f5af005faaf5ffa, 0x4477ee22bbffff44bbffffdddd881122, 0x3f3fededb0b0fbfbc7c7f2f2d7d71d1d, 0xfad7fad70bbf0bbfe52fe52fedd8edd8, 0xff8ff118ff8ff11818f7efff18f7efff, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q32 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e32 : test g32 q32 = true := by decide
def g33 : Array Nat := #[0x33cf03f3fff333ffccf3fc0fcc0cffc, 0xa00f5afafaaafffa5ffaf5055ff5055f, 0x44ffff22229999ddbb77eedd44ee77bb, 0xbfbfececd9d96d6d4747f3f3bebe8b8b, 0xfb57fb579dd69dd6e4afe4af7bb17bb1, 0x7ee7e7997ee7e799999ff97e999ff97e, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q33 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e33 : test g33 q33 = true := by decide
def g34 : Array Nat := #[0xcff33cfcc00ffcff3c3cc33ffff33f, 0xa5fa5fff5ff5a55f5a0ff000faaa5ffa, 0x5577ee33bbeeff44aaffffccdd991122, 0x2f2fececb1b1fbfbd7d7f3f3d6d61d1d, 0xfbc7fbc70bbe0bbee43fe43fedd9edd9, 0xfe9ff119fe9ff11919e7effe19e7effe, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q34 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e34 : test g34 q34 = true := by decide
def g35 : Array Nat := #[0xcff300fcfc333fff3c3cff3fc3cffc, 0xa5fa5fa55faffffa5a0ff05afaf0055f, 0x5577eeaabb7766ddaaffff55dd0088bb, 0x2f2ff4f4a9a99d9dd7d7ebebcece7b7b, 0xfbdffbdf13d813d8e427e427f5bff5bf, 0xfe87e97ffe87e97f19fff79819fff798, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q35 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e35 : test g35 q35 = true := by decide
def g36 : Array Nat := #[0x33cf30fffff333ffccf3cf03cc0cffc, 0xa00f5faa5aaafffa5ffaf055fff5055f, 0xbbffeecc559966dd4477ff3333ee88bb, 0x4f4ff2f2a9a99d9db7b7ededcece7b7b, 0xf5b7f5b71dd61dd6ea4fea4ffbb1fbb1, 0xfee7e979fee7e979199ff79e199ff79e, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q36 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e36 : test g36 q36 = true := by decide
def g37 : Array Nat := #[0x3fcf3333fff033cfc0f3cccfcc0ffff, 0xa0af5ff0faaaafff5f5af00f5ff5555a, 0xbb77ee55dd6677cc44ffffaabb1199aa, 0xcfcfeaead9d973733737f5f5bebe9595, 0xf52ff52f8dd88dd8ead7ead76bbf6bbf, 0x7e97f99f7e97f99f99efe77899efe778, 0xfff81fffe77ffee7fff81fffe77ffee7]
def q37 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e37 : test g37 q37 = true := by decide
def g38 : Array Nat := #[0x3fffff03c003cfcfc33cf0fffff30cf0, 0x555aa5ffaaffaf5fff0a5a5a55f5faa, 0x229966bbdd7777bbccffff55aaee11cc, 0xd9d9fdfd27279a9a3f3f63635e5efdfd, 0xe53ee53e9cde9cde7bd87bd8fba7fba7, 0xfffe79e1fffe79e1811ffe9f811ffe9f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q38 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e38 : test g38 q38 = true := by decide
def g39 : Array Nat := #[0x3ffff3c3ccc3ccf3c33cfc3ff3330fcc, 0x555a0fff00fffaffff0af05afff5af0, 0x2299ee3355ff99ddccff77dd2266ffaa, 0xd9d97575afaf7c7c3f3febebd6d61b1b, 0xedbeedbe9ab69ab673587358fdcffdcf, 0xf77e7f89f77e7f89899ff8f7899ff8f7, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q39 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e39 : test g39 q39 = true := by decide
def g40 : Array Nat := #[0x3fffcf03f003fcffc33cc0ffcff33fc0, 0x555fa5faaafafa5fff0f5a5f55f0afa, 0x229977bbcc7777aaccffee55bbee11dd, 0xd9d9eded37379b9b3f3f73734e4efcfc, 0xf53ef53e9dce9dce6bd86bd8fab7fab7, 0xeffe78f1effe78f1911fff8f911fff8f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q40 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e40 : test g40 q40 = true := by decide
def g41 : Array Nat := #[0x3fffc3c3fcc3ffc3c33ccc3fc3333cfc, 0x555f0ffa00faafffff0ff05ffff0fa0, 0x2299ff3344ff99ccccff66dd3366ffbb, 0xd9d96565bfbf7d7d3f3ffbfbc6c61a1a, 0xfdbefdbe9ba69ba663586358fcdffcdf, 0xe77e7e99e77e7e99999ff9e7999ff9e7, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q41 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e41 : test g41 q41 = true := by decide
def g42 : Array Nat := #[0x3ff0ff03cfffcfc0c333f0fff00f0cff, 0x55aaa5ff555fafaffffa5a5aaa55fa5, 0x22ff66bbbb6677ddcc99ff55ccff11aa, 0xdfdffdfd46469c9c393963633f3ffbfb, 0xe538e5389abf9abf7bde7bdefdc6fdc6, 0xf99f79e7f99f79e7877efe99877efe99, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q42 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e42 : test g42 q42 = true := by decide
def g43 : Array Nat := #[0x3ff0f3c3c33fccfcc333fc3ffccf0fc3, 0x55aa0fffff5ffa0ffffaf05a0055aff, 0x22ffee3333ee99bbcc9977dd4477ffcc, 0xdfdf7575cece7a7a3939ebebb7b71d1d, 0xedb8edb89cd79cd7735e735efbaefbae, 0xf11f7f8ff11f7f8f8ffef8f18ffef8f1, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q43 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e43 : test g43 q43 = true := by decide
def g44 : Array Nat := #[0x3ff0cf03fffffcf0c333c0ffc00f3fcf, 0x55afa5fa555afaafffff5a5faa50af5, 0x22ff77bbaa6677cccc99ee55ddff11bb, 0xdfdfeded56569d9d393973732f2ffafa, 0xf538f5389baf9baf6bde6bdefcd6fcd6, 0xe99f78f7e99f78f7977eff89977eff89, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q44 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e44 : test g44 q44 = true := by decide
def g45 : Array Nat := #[0x3ff0c3c3f33fffccc333cc3fcccf3cf3, 0x55af0ffaff5aaf0ffffff05f0050faf, 0x22ffff3322ee99aacc9966dd5577ffdd, 0xdfdf6565dede7b7b3939fbfba7a71c1c, 0xfdb8fdb89dc79dc7635e635efabefabe, 0xe11f7e9fe11f7e9f9ffef9e19ffef9e1, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q45 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e45 : test g45 q45 = true := by decide
def g46 : Array Nat := #[0x33f0fc0fcc3fcfc3cf33f3f3f3cf0cfc, 0xf5aaf55f0f5fafff5ffa0afaf055fa0, 0x55ff77ccaaee77ccbb99ee22dd7711bb, 0xd8d8fbfbc7c79d9d3e3e6565bebefafa, 0xe33fe33f9b3e9b3e7dd97dd9fc47fc47, 0xff1f78e1ff1f78e181feff9f81feff9f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q46 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e46 : test g46 q46 = true := by decide
def g47 : Array Nat := #[0x33f0fccfcc3f0ff3cf33f333f3cfcccc, 0xf5aaff5f0f55aaff5ffa00faf05fff0, 0x55ff7744aaeeff22bb99eeaadd779955, 0xd8d87b7bc7c7fdfd3e3ee5e5bebe9a9a, 0xe3bfe3bf1bde1bde7d597d597ca77ca7, 0xff1ff881ff1ff88181fe7fff81fe7fff, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q47 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e47 : test g47 q47 = true := by decide
def g48 : Array Nat := #[0x33f0cc0ffc3ffcf3cf33c3f3c3cf3fcc, 0xf5aff55a0f5afaff5fff0afff050af0, 0x55ff66ccbbee77ddbb99ff22cc7711aa, 0xd8d8ebebd7d79c9c3e3e7575aeaefbfb, 0xf33ff33f9a2e9a2e6dd96dd9fd57fd57, 0xef1f79f1ef1f79f191fefe8f91fefe8f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q48 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e48 : test g48 q48 = true := by decide
def g49 : Array Nat := #[0x33f3ff03ccffcfc0cf30f0fff30f0cff, 0xf5faa5ff055fafaf5faa5a5afa55fa5, 0x55ee66bbaa6677ddbb88ff55ddff11aa, 0xd9d9fdfd47479c9c3f3f63633e3efbfb, 0xe239e2399bbf9bbf7cdf7cdffcc6fcc6, 0xff9e79e7ff9e79e7817ffe99817ffe99, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q49 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e49 : test g49 q49 = true := by decide
def g50 : Array Nat := #[0x33f3fc03cc3fcfc0cf30f3fff3cf0cff, 0xf5faf5ff0f5fafaf5faa0a5af055fa5, 0x55ee77bbaaee77ddbb88ee55dd7711aa, 0xd9d9fcfcc7c79c9c3f3f6262bebefbfb, 0xe339e3399b3f9b3f7ddf7ddffc46fc46, 0xff1e78e7ff1e78e781ffff9981ffff99, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q50 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e50 : test g50 q50 = true := by decide
def g51 : Array Nat := #[0x33f3cf03fcfffcf0cf30c0ffc30f3fcf, 0xf5ffa5fa055afaaf5faf5a5ffa50af5, 0x55ee77bbbb6677ccbb88ee55ccff11bb, 0xd9d9eded57579d9d3f3f73732e2efafa, 0xf239f2399aaf9aaf6cdf6cdffdd6fdd6, 0xef9e78f7ef9e78f7917fff89917fff89, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q51 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e51 : test g51 q51 = true := by decide
def g52 : Array Nat := #[0x33f3c3c3f03fffcccf30cc3fcfcf3cf3, 0xf5ff0ffaaf5aaf0f5faff05f5050faf, 0x55eeff3333ee99aabb8866dd4477ffdd, 0xd9d96565dfdf7b7b3f3ffbfba6a61c1c, 0xfab9fab99cc79cc7645f645ffbbefbbe, 0xe71e7e9fe71e7e9f99fff9e199fff9e1, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q52 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e52 : test g52 q52 = true := by decide
def g53 : Array Nat := #[0x33ffcc0ff3c3fcfccf3cc3f3cc333fc3, 0xf55ff55af0fafa0f5f0f0aff0ff0aff, 0x559966ccddff77bbbbffff22aa6611cc, 0xdedeebebb6b69a9a38387575cfcffdfd, 0xf339f3399c4f9c4f6ddf6ddffb36fb36, 0xe97e79f7e97e79f7979ffe89979ffe89, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q53 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e53 : test g53 q53 = true := by decide
def g54 : Array Nat := #[0x33ffcccff3c33ccccf3cc333cc33fff3, 0xf55fff5af0f0ff0f5f0f00ff0ffaaaf, 0x55996644ddffff55bbffffaaaa669922, 0xdede6b6bb6b6fafa3838f5f5cfcf9d9d, 0xf3b9f3b91caf1caf6d5f6d5f7bd67bd6, 0xe97ef997e97ef997979f7ee9979f7ee9, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q54 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e54 : test g54 q54 = true := by decide
def g55 : Array Nat := #[0x33fcff03c303cfcfcf3ff0fffcf30cf0, 0xf50aa5fffaffaf5f5f5a5a5a05f5faa, 0x558866bbcc7777bbbbeeff55bbee11cc, 0xdfdffdfd26269a9a393963635f5ffdfd, 0xe23fe23f9dde9dde7cd97cd9faa7faa7, 0xf9ff79e1f9ff79e1871efe9f871efe9f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q55 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e55 : test g55 q55 = true := by decide
def g56 : Array Nat := #[0x33fccf03f303fcffcf3fc0ffccf33fc0, 0xf50fa5fafafafa5f5f5f5a5f05f0afa, 0x558877bbdd7777aabbeeee55aaee11dd, 0xdfdfeded36369b9b393973734f4ffcfc, 0xf23ff23f9cce9cce6cd96cd9fbb7fbb7, 0xe9ff78f1e9ff78f1971eff8f971eff8f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q56 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e56 : test g56 q56 = true := by decide
def g57 : Array Nat := #[0x33fccc03f3c3fcffcf3fc3ffcc333fc0, 0xf50ff5faf0fafa5f5f5f0a5f0ff0afa, 0x558866bbddff77aabbeeff55aa6611dd, 0xdfdfececb6b69b9b39397272cfcffcfc, 0xf33ff33f9c4e9c4e6dd96dd9fb37fb37, 0xe97f79f1e97f79f1979efe8f979efe8f, 0xfee79ffe7ff9e77ffee79ffe7ff9e77f]
def q57 : Array Nat := #[40, 40, 40, 42, 42, 44, 52]
theorem e57 : test g57 q57 = true := by decide
def g58 : Array Nat := #[0x3ffff303cc033cffc33cc0fff3cfffc0, 0xaa55faff05f0faaf0fffa55affa55f5, 0x1155ee77aabbff99ffccdd99dd7766ee, 0xe5e5f9f91f1fe7e73f3f4f4f7272bcbc, 0xdd3edd3ef5f2f5f26be46be4ae9fae9f, 0xfbfe2ccdfbfe2ccd8537bfb38537bfb3, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q58 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e58 : test g58 q58 = true := by decide
def g59 : Array Nat := #[0x3fffc3c3fcc33fc3c33cf03fc30ffcfc, 0xaa5ff0f50fff5f0f0ff5af50f5aafaf, 0x1155ccff8833eeffffccff11ffff7788, 0xe5e55959bfbf3d3d3f3fefefd2d26666, 0xfdbefdbee79ae79a4b644b64bcf7bcf7, 0xdb7e3ea5db7e3ea5a5b7addba5b7addb, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q59 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e59 : test g59 q59 = true := by decide
def g60 : Array Nat := #[0x3ffcff03c33cf3f0c33fccfffcf030cf, 0xaaf5aafffff5fa5f0f5ff55a05a05fa, 0x1177aa77cc33eeffffee9999bbff7788, 0xe7e7fdfd3333a4a43d3d4b4b5e5effff, 0xd93cd93cb6deb6de6fe66fe6edb3edb3, 0xfdd66dcbfdd66dcb831ffeb5831ffeb5, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q60 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e60 : test g60 q60 = true := by decide
def g61 : Array Nat := #[0x3ffcff03c003f3f3c33fccffffcf30cc, 0xaaf5aaff55f5faff0f5ff55aafa05f0, 0x1177aa77eebbeeddffee9999997777aa, 0xe7e7fdfd1b1ba6a63d3d4b4b7676fdfd, 0xd93cd93cb4f6b4f66fe66fe6ef9bef9b, 0xfffc6dc9fffc6dc98135feb78135feb7, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q61 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e61 : test g61 q61 = true := by decide
def g62 : Array Nat := #[0x3ffcf303cf3cfcfcc33fc0fff0f03fc3, 0xaaf5faffaff5fa0f0f5fa55a55a05ff, 0x1177ee778833bbbbffeedd99ffff22cc, 0xe7e7f9f93737a5a53d3d4f4f5a5afefe, 0xdd3cdd3cb7dab7da6be66be6ecb7ecb7, 0xf9d66ccff9d66ccf871fffb1871fffb1, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q62 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e62 : test g62 q62 = true := by decide
def g63 : Array Nat := #[0x3ffcf303cc03fcffc33fc0fff3cf3fc0, 0xaaf5faff05f5faaf0f5fa55affa05f5, 0x1177ee77aabbbb99ffeedd99dd7722ee, 0xe7e7f9f91f1fa7a73d3d4f4f7272fcfc, 0xdd3cdd3cb5f2b5f26be66be6ee9fee9f, 0xfbfc6ccdfbfc6ccd8535ffb38535ffb3, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q63 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e63 : test g63 q63 = true := by decide
def g64 : Array Nat := #[0x3ffccfc3f3fcf0ccc33ffc3fcc3033f3, 0xaaffa0f5f5fa5fff0f55ff500faffa0, 0x117788ffeebbff99ffeebb11997766ee, 0xe7e75d5d93937e7e3d3debebfefe2525, 0xf9bcf9bca4b6a4b64f664f66ffdbffdb, 0xdd567fa3dd567fa3a39fecdda39fecdd, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q64 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e64 : test g64 q64 = true := by decide
def g65 : Array Nat := #[0x3ffccfc3f0c3f0cfc33ffc3fcf0f33f0, 0xaaffa0f55ffa5f5f0f55ff50a5affaa, 0x117788ffcc33ffbbffeebb11bbff66cc, 0xe7e75d5dbbbb7c7c3d3debebd6d62727, 0xf9bcf9bca69ea69e4f664f66fdf3fdf3, 0xdf7c7fa1df7c7fa1a1b5ecdfa1b5ecdf, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q65 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e65 : test g65 q65 = true := by decide
def g66 : Array Nat := #[0x3fccc3c3cf3f3ff0c30ff03ff0f3fccf, 0xaffff0f0afaf5aaf0a55af5555faff5, 0x1166ccffbbddeeccffffff11cc1177bb, 0xf7f75959f6f62f2f2d2defef9b9b7474, 0xfdacfdacf5d3f5d34b764b76aebeaebe, 0xc9373eb7c9373eb7b7feadc9b7feadc9, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q66 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e66 : test g66 q66 = true := by decide
def g67 : Array Nat := #[0x333cf30fcccf3cffcfffc0f3f303ffc0, 0xfff5faaf0fa0faaf5a5fa50af5f55f5, 0x55ccee33aa77ff99bb55ddddddbb66ee, 0xacacfdfd9b9be7e776764b4bf6f6bcbc, 0xd977d977f576f5766fad6fadae1bae1b, 0xff372cc9ff372cc981febfb781febfb7, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q67 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e67 : test g67 q67 = true := by decide
def g68 : Array Nat := #[0x333ff03fcc0f3cfccffcc3c3f3c3ffc3, 0xffa5af5f05a0faff5a0ff0fafff55f0, 0x55ddff11aaffff88bb44ccffdd3366ff, 0xadadefef1b1be6e6777759597676bdbd, 0xd865d865f5f7f5f76ebf6ebfae9aae9a, 0xffb62ddbffb62ddb817fbea5817fbea5, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q68 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e68 : test g68 q68 = true := by decide
def g69 : Array Nat := #[0x333ff3ffcccffcf0cffcc003f3033fcf, 0xffa5f55f0faaf55f5a0faafaf5ff50a, 0x55ddee99aa7777ccbb44dd77ddbbeebb, 0xadad6e6e9b9baeae7777d8d8f6f6f5f5, 0xd9e5d9e575bf75bf6f3f6f3f2ed22ed2, 0xff36ac93ff36ac9381ff3fed81ff3fed, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q69 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e69 : test g69 q69 = true := by decide
def g70 : Array Nat := #[0x333ff30fcff0fcfccffcc0f3f03c3fc3, 0xff55faafa5a5fa0f5affa50a5ff05ff, 0x55eeee3388ffbbbbbb77ddddff3322cc, 0xaeaefdfdb3b3a5a574744b4bdedefefe, 0xd975d975b75eb75e6faf6fafec33ec33, 0xfd1f6ccbfd1f6ccb83d6ffb583d6ffb5, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q70 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e70 : test g70 q70 = true := by decide
def g71 : Array Nat := #[0x333cf3ffcff03cf3cfffc003f03cffcc, 0xff05f55fa5aff5ff5aafaafa5ffa500, 0x55ffee9988ff33eebb66dd77ff33aa99, 0xafaf6e6eb3b3ecec7575d8d8dedeb7b7, 0xd9e7d9e7379737976f3d6f3d6cfa6cfa, 0xfd1eec91fd1eec9183d77fef83d77fef, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q71 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e71 : test g71 q71 = true := by decide
def g72 : Array Nat := #[0x333cfc3fc330f3f3cfffcfc3fcfc30cc, 0xff05ff5fffa5fa0f5aafa0fa05f05ff, 0x55ffbb11cc77eeeebb6688ffbbbb7799, 0xafafebeb3737a5a575755d5d5a5afefe, 0xdc67dc67b6dbb6db6abd6abdedb6edb6, 0xf99e6cddf99e6cdd8757ffa38757ffa3, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q72 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e72 : test g72 q72 = true := by decide
def g73 : Array Nat := #[0x333cffffc3f033ffcfffcc03fc3cf0c0, 0xff05a55ff5aff5af5aaffafa0ffa505, 0x55ffaa99ccff66aabb669977bb33ffdd, 0xafaf6a6ab7b7eded7575dcdcdadab6b6, 0xdde7dde7369336936b3d6b3d6dfe6dfe, 0xf91eed95f91eed9587d77eeb87d77eeb, 0xfedbb7fe7feddb7ffedbb7fe7feddb7f]
def q73 : Array Nat := #[40, 40, 42, 42, 42, 42, 52]
theorem e73 : test g73 q73 = true := by decide
def catalogue : List (Array Nat × Array Nat) := [(g0, q0), (g1, q1), (g2, q2), (g3, q3), (g4, q4), (g5, q5), (g6, q6), (g7, q7), (g8, q8), (g9, q9), (g10, q10), (g11, q11), (g12, q12), (g13, q13), (g14, q14), (g15, q15), (g16, q16), (g17, q17), (g18, q18), (g19, q19), (g20, q20), (g21, q21), (g22, q22), (g23, q23), (g24, q24), (g25, q25), (g26, q26), (g27, q27), (g28, q28), (g29, q29), (g30, q30), (g31, q31), (g32, q32), (g33, q33), (g34, q34), (g35, q35), (g36, q36), (g37, q37), (g38, q38), (g39, q39), (g40, q40), (g41, q41), (g42, q42), (g43, q43), (g44, q44), (g45, q45), (g46, q46), (g47, q47), (g48, q48), (g49, q49), (g50, q50), (g51, q51), (g52, q52), (g53, q53), (g54, q54), (g55, q55), (g56, q56), (g57, q57), (g58, q58), (g59, q59), (g60, q60), (g61, q61), (g62, q62), (g63, q63), (g64, q64), (g65, q65), (g66, q66), (g67, q67), (g68, q68), (g69, q69), (g70, q70), (g71, q71), (g72, q72), (g73, q73)]
theorem physical : catalogue.length = 74 ∧ (catalogue.all fun z => test z.1 z.2) = true := by
  constructor
  · decide
  · simp only [catalogue, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e62, e63, e64, e65, e66, e67, e68, e69, e70, e71, e72, e73]
#print axioms physical
end Atlas69
