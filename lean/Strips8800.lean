import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk8800 : Batch 8800 40 ⟨true,8297698946913,22963⟩ ⟨true,8317445054623,23519⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8840 : Batch 8840 40 ⟨true,8317445054623,23519⟩ ⟨true,8336949899578,24114⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8880 : Batch 8880 40 ⟨true,8336949899578,24114⟩ ⟨true,8356220047151,24759⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8920 : Batch 8920 40 ⟨true,8356220047151,24759⟩ ⟨true,8375261801761,25458⟩ :=
  batchOf (by decide +kernel)

private theorem chunk8960 : Batch 8960 40 ⟨true,8375261801761,25458⟩ ⟨true,8394081220548,26223⟩ :=
  batchOf (by decide +kernel)

private theorem chunk9000 : Batch 9000 40 ⟨true,8394081220548,26223⟩ ⟨true,8412684126163,27067⟩ :=
  batchOf (by decide +kernel)

private theorem chunk9040 : Batch 9040 40 ⟨true,8412684126163,27067⟩ ⟨true,8431076118717,28011⟩ :=
  batchOf (by decide +kernel)

private theorem chunk9080 : Batch 9080 40 ⟨true,8431076118717,28011⟩ ⟨true,8449262587025,29079⟩ :=
  batchOf (by decide +kernel)

private theorem chunk9120 : Batch 9120 40 ⟨true,8449262587025,29079⟩ ⟨true,8467248719102,30312⟩ :=
  batchOf (by decide +kernel)

private theorem chunk9160 : Batch 9160 40 ⟨true,8467248719102,30312⟩ ⟨true,8485039512032,31770⟩ :=
  batchOf (by decide +kernel)

private theorem chunk9200 : Batch 9200 40 ⟨true,8485039512032,31770⟩ ⟨true,8502639781259,33554⟩ :=
  batchOf (by decide +kernel)

private theorem chunk9240 : Batch 9240 40 ⟨true,8502639781259,33554⟩ ⟨true,8520054169286,35852⟩ :=
  batchOf (by decide +kernel)

private theorem chunk9280 : Batch 9280 40 ⟨true,8520054169286,35852⟩ ⟨true,8537287153874,39092⟩ :=
  batchOf (by decide +kernel)

private theorem chunk9320 : Batch 9320 40 ⟨true,8537287153874,39092⟩ ⟨true,8554343055774,44651⟩ :=
  batchOf (by decide +kernel)

theorem group8800 : Batch 8800 560 ⟨true,8297698946913,22963⟩ ⟨true,8554343055774,44651⟩ :=
  (compose (compose (compose chunk8800 (compose chunk8840 chunk8880)) (compose (compose chunk8920 chunk8960) (compose chunk9000 chunk9040))) (compose (compose chunk9080 (compose chunk9120 chunk9160)) (compose (compose chunk9200 chunk9240) (compose chunk9280 chunk9320))))

#print axioms group8800
end Energy
