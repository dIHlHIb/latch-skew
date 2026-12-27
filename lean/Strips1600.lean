import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk1600 : Batch 1600 40 ⟨true,1154392971675,0⟩ ⟨true,1195354960098,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1640 : Batch 1640 40 ⟨true,1195354960098,0⟩ ⟨true,1236415573910,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1680 : Batch 1680 40 ⟨true,1236415573910,0⟩ ⟨true,1277573730967,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1720 : Batch 1720 40 ⟨true,1277573730967,0⟩ ⟨true,1318828330286,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1760 : Batch 1760 40 ⟨true,1318828330286,0⟩ ⟨true,1360178252120,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1800 : Batch 1800 40 ⟨true,1360178252120,0⟩ ⟨true,1401622358050,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1840 : Batch 1840 40 ⟨true,1401622358050,0⟩ ⟨true,1443159491059,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1880 : Batch 1880 40 ⟨true,1443159491059,0⟩ ⟨true,1484788475634,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1920 : Batch 1920 40 ⟨true,1484788475634,0⟩ ⟨true,1526508117877,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1960 : Batch 1960 40 ⟨true,1526508117877,0⟩ ⟨true,1568317205610,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2000 : Batch 2000 40 ⟨true,1568317205610,0⟩ ⟨true,1610214508505,120⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2040 : Batch 2040 40 ⟨true,1610214508505,120⟩ ⟨true,1652198778209,240⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2080 : Batch 2080 40 ⟨true,1652198778209,240⟩ ⟨true,1694268748481,360⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2120 : Batch 2120 40 ⟨true,1694268748481,360⟩ ⟨true,1736423135345,480⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2160 : Batch 2160 40 ⟨true,1736423135345,480⟩ ⟨true,1778660637242,600⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2200 : Batch 2200 40 ⟨true,1778660637242,600⟩ ⟨true,1820979935187,720⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2240 : Batch 2240 40 ⟨true,1820979935187,720⟩ ⟨true,1863379692953,840⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2280 : Batch 2280 40 ⟨true,1863379692953,840⟩ ⟨true,1905858557248,960⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2320 : Batch 2320 40 ⟨true,1905858557248,960⟩ ⟨true,1948415157896,1080⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2360 : Batch 2360 40 ⟨true,1948415157896,1080⟩ ⟨true,1991048108045,1200⟩ :=
  batchOf (by decide +kernel)

theorem group1600 : Batch 1600 800 ⟨true,1154392971675,0⟩ ⟨true,1991048108045,1200⟩ :=
  (compose (compose (compose (compose chunk1600 chunk1640) (compose chunk1680 (compose chunk1720 chunk1760))) (compose (compose chunk1800 chunk1840) (compose chunk1880 (compose chunk1920 chunk1960)))) (compose (compose (compose chunk2000 chunk2040) (compose chunk2080 (compose chunk2120 chunk2160))) (compose (compose chunk2200 chunk2240) (compose chunk2280 (compose chunk2320 chunk2360)))))

#print axioms group1600
end Energy
