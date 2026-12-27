import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk8000 : Batch 8000 40 ⟨true,7838889186759,16097⟩ ⟨true,7865417606174,16337⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8040 : Batch 8040 40 ⟨true,7865417606174,16337⟩ ⟨true,7891485234964,16577⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8080 : Batch 8080 40 ⟨true,7891485234964,16577⟩ ⟨true,7917109117801,16817⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8120 : Batch 8120 40 ⟨true,7917109117801,16817⟩ ⟨true,7942305376458,17074⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8160 : Batch 8160 40 ⟨true,7942305376458,17074⟩ ⟨true,7967089275287,17354⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8200 : Batch 8200 40 ⟨true,7967089275287,17354⟩ ⟨true,7991475281002,17634⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8240 : Batch 8240 40 ⟨true,7991475281002,17634⟩ ⟨true,8015477117326,17914⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8280 : Batch 8280 40 ⟨true,8015477117326,17914⟩ ⟨true,8039107815029,18199⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8320 : Batch 8320 40 ⟨true,8039107815029,18199⟩ ⟨true,8062379757865,18519⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8360 : Batch 8360 40 ⟨true,8062379757865,18519⟩ ⟨true,8085304724722,18839⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8400 : Batch 8400 40 ⟨true,8085304724722,18839⟩ ⟨true,8107893928400,19159⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8440 : Batch 8440 40 ⟨true,8107893928400,19159⟩ ⟨true,8130158051353,19514⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8480 : Batch 8480 40 ⟨true,8130158051353,19514⟩ ⟨true,8152107278635,19874⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8520 : Batch 8520 40 ⟨true,8152107278635,19874⟩ ⟨true,8173751328344,20246⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8560 : Batch 8560 40 ⟨true,8173751328344,20246⟩ ⟨true,8195099479739,20646⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8600 : Batch 8600 40 ⟨true,8195099479739,20646⟩ ⟨true,8216160599315,21056⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8640 : Batch 8640 40 ⟨true,8216160599315,21056⟩ ⟨true,8236943164941,21496⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8680 : Batch 8680 40 ⟨true,8236943164941,21496⟩ ⟨true,8257455288260,21958⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8720 : Batch 8720 40 ⟨true,8257455288260,21958⟩ ⟨true,8277704735518,22443⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8760 : Batch 8760 40 ⟨true,8277704735518,22443⟩ ⟨true,8297698946913,22963⟩ :=
  batchOf (by decide +kernel)

theorem group8000 : Batch 8000 800 ⟨true,7838889186759,16097⟩ ⟨true,8297698946913,22963⟩ :=
  (compose (compose (compose (compose chunk8000 chunk8040) (compose chunk8080 (compose chunk8120 chunk8160))) (compose (compose chunk8200 chunk8240) (compose chunk8280 (compose chunk8320 chunk8360)))) (compose (compose (compose chunk8400 chunk8440) (compose chunk8480 (compose chunk8520 chunk8560))) (compose (compose chunk8600 chunk8640) (compose chunk8680 (compose chunk8720 chunk8760)))))

#print axioms group8000
end Energy
