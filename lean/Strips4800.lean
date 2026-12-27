import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk4800 : Batch 4800 40 ⟨true,4628495029373,6060⟩ ⟨true,4672687253845,6140⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4840 : Batch 4840 40 ⟨true,4672687253845,6140⟩ ⟨true,4716850307492,6220⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4880 : Batch 4880 40 ⟨true,4716850307492,6220⟩ ⟨true,4760982437268,6300⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4920 : Batch 4920 40 ⟨true,4760982437268,6300⟩ ⟨true,4805081897549,6380⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4960 : Batch 4960 40 ⟨true,4805081897549,6380⟩ ⟨true,4849146950572,6460⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5000 : Batch 5000 40 ⟨true,4849146950572,6460⟩ ⟨true,4893175866812,6540⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5040 : Batch 5040 40 ⟨true,4893175866812,6540⟩ ⟨true,4937166925387,6620⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5080 : Batch 5080 40 ⟨true,4937166925387,6620⟩ ⟨true,4981118414437,6700⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5120 : Batch 5120 40 ⟨true,4981118414437,6700⟩ ⟨true,5025028631513,6780⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5160 : Batch 5160 40 ⟨true,5025028631513,6780⟩ ⟨true,5068895883957,6860⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5200 : Batch 5200 40 ⟨true,5068895883957,6860⟩ ⟨true,5112718489263,6940⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5240 : Batch 5240 40 ⟨true,5112718489263,6940⟩ ⟨true,5156494775454,7020⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5280 : Batch 5280 40 ⟨true,5156494775454,7020⟩ ⟨true,5200223081437,7100⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5320 : Batch 5320 40 ⟨true,5200223081437,7100⟩ ⟨true,5243901757359,7180⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5360 : Batch 5360 40 ⟨true,5243901757359,7180⟩ ⟨true,5287529164951,7260⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5400 : Batch 5400 40 ⟨true,5287529164951,7260⟩ ⟨true,5331103622792,7340⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5440 : Batch 5440 40 ⟨true,5331103622792,7340⟩ ⟨true,5374623250300,7420⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5480 : Batch 5480 40 ⟨true,5374623250300,7420⟩ ⟨true,5418086130653,7500⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5520 : Batch 5520 40 ⟨true,5418086130653,7500⟩ ⟨true,5461490362565,7580⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5560 : Batch 5560 40 ⟨true,5461490362565,7580⟩ ⟨true,5504834060731,7660⟩ :=
  batchOf (by decide +kernel)

theorem group4800 : Batch 4800 800 ⟨true,4628495029373,6060⟩ ⟨true,5504834060731,7660⟩ :=
  (compose (compose (compose (compose chunk4800 chunk4840) (compose chunk4880 (compose chunk4920 chunk4960))) (compose (compose chunk5000 chunk5040) (compose chunk5080 (compose chunk5120 chunk5160)))) (compose (compose (compose chunk5200 chunk5240) (compose chunk5280 (compose chunk5320 chunk5360))) (compose (compose chunk5400 chunk5440) (compose chunk5480 (compose chunk5520 chunk5560)))))

#print axioms group4800
end Energy
