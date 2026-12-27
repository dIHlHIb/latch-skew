import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk0 : Batch 0 40 ⟨true,0,0⟩ ⟨true,16960713598,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk40 : Batch 40 40 ⟨true,16960713598,0⟩ ⟨true,34282209102,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk80 : Batch 80 40 ⟨true,34282209102,0⟩ ⟨true,51978065537,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk120 : Batch 120 40 ⟨true,51978065537,0⟩ ⟨true,70062212188,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk160 : Batch 160 40 ⟨true,70062212188,0⟩ ⟨true,88549343880,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk200 : Batch 200 40 ⟨true,88549343880,0⟩ ⟨true,107454977682,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk240 : Batch 240 40 ⟨true,107454977682,0⟩ ⟨true,126795514974,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk280 : Batch 280 40 ⟨true,126795514974,0⟩ ⟨true,146588309452,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk320 : Batch 320 40 ⟨true,146588309452,0⟩ ⟨true,166851741797,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk360 : Batch 360 40 ⟨true,166851741797,0⟩ ⟨true,187605301803,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk400 : Batch 400 40 ⟨true,187605301803,0⟩ ⟨true,208869678868,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk440 : Batch 440 40 ⟨true,208869678868,0⟩ ⟨true,230666861880,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk480 : Batch 480 40 ⟨true,230666861880,0⟩ ⟨true,253020249730,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk520 : Batch 520 40 ⟨true,253020249730,0⟩ ⟨true,275954773799,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk560 : Batch 560 40 ⟨true,275954773799,0⟩ ⟨true,299497034032,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk600 : Batch 600 40 ⟨true,299497034032,0⟩ ⟨true,323675450440,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk640 : Batch 640 40 ⟨true,323675450440,0⟩ ⟨true,348520432182,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk680 : Batch 680 40 ⟨true,348520432182,0⟩ ⟨true,374064566713,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk720 : Batch 720 40 ⟨true,374064566713,0⟩ ⟨true,400342831978,0⟩ :=
  batchOf (by decide +kernel)

private theorem chunk760 : Batch 760 40 ⟨true,400342831978,0⟩ ⟨true,427392835046,0⟩ :=
  batchOf (by decide +kernel)

theorem group0 : Batch 0 800 ⟨true,0,0⟩ ⟨true,427392835046,0⟩ :=
  (compose (compose (compose (compose chunk0 chunk40) (compose chunk80 (compose chunk120 chunk160))) (compose (compose chunk200 chunk240) (compose chunk280 (compose chunk320 chunk360)))) (compose (compose (compose chunk400 chunk440) (compose chunk480 (compose chunk520 chunk560))) (compose (compose chunk600 chunk640) (compose chunk680 (compose chunk720 chunk760)))))

#print axioms group0
end Energy
