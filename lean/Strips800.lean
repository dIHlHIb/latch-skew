import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk800 : Batch 800 40 ⟨true,427392835046,0⟩ ⟨true,455255081246,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk840 : Batch 840 40 ⟨true,455255081246,0⟩ ⟨true,483973278655,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk880 : Batch 880 40 ⟨true,483973278655,0⟩ ⟨true,513594683612,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk920 : Batch 920 40 ⟨true,513594683612,0⟩ ⟨true,544170494076,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk960 : Batch 960 40 ⟨true,544170494076,0⟩ ⟨true,575756299036,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1000 : Batch 1000 40 ⟨true,575756299036,0⟩ ⟨true,608412593813,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1040 : Batch 1040 40 ⟨true,608412593813,0⟩ ⟨true,642205373208,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1080 : Batch 1080 40 ⟨true,642205373208,0⟩ ⟨true,677206817027,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1120 : Batch 1120 40 ⟨true,677206817027,0⟩ ⟨true,713496085846,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1160 : Batch 1160 40 ⟨true,713496085846,0⟩ ⟨true,751160248956,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1200 : Batch 1200 40 ⟨true,751160248956,0⟩ ⟨true,790295371753,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1240 : Batch 1240 40 ⟨true,790295371753,0⟩ ⟨true,830338302793,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1280 : Batch 1280 40 ⟨true,830338302793,0⟩ ⟨true,870487102427,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1320 : Batch 1320 40 ⟨true,870487102427,0⟩ ⟨true,910738869298,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1360 : Batch 1360 40 ⟨true,910738869298,0⟩ ⟨true,951093282737,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1400 : Batch 1400 40 ⟨true,951093282737,0⟩ ⟨true,991550013096,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1440 : Batch 1440 40 ⟨true,991550013096,0⟩ ⟨true,1032108721734,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1480 : Batch 1480 40 ⟨true,1032108721734,0⟩ ⟨true,1072769060937,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1520 : Batch 1520 40 ⟨true,1072769060937,0⟩ ⟨true,1113530671894,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk1560 : Batch 1560 40 ⟨true,1113530671894,0⟩ ⟨true,1154392971675,0⟩ :=
  batchOf (by decide +kernel)

theorem group800 : Batch 800 800 ⟨true,427392835046,0⟩ ⟨true,1154392971675,0⟩ :=
  (compose (compose (compose (compose chunk800 chunk840) (compose chunk880 (compose chunk920 chunk960))) (compose (compose chunk1000 chunk1040) (compose chunk1080 (compose chunk1120 chunk1160)))) (compose (compose (compose chunk1200 chunk1240) (compose chunk1280 (compose chunk1320 chunk1360))) (compose (compose chunk1400 chunk1440) (compose chunk1480 (compose chunk1520 chunk1560)))))

#print axioms group800
end Energy
