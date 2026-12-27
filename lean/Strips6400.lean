import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk6400 : Batch 6400 40 ⟨true,6356295560183,9754⟩ ⟨true,6397997042910,9874⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6440 : Batch 6440 40 ⟨true,6397997042910,9874⟩ ⟨true,6439613815108,9994⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6480 : Batch 6480 40 ⟨true,6439613815108,9994⟩ ⟨true,6481146445365,10114⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6520 : Batch 6520 40 ⟨true,6481146445365,10114⟩ ⟨true,6522595497463,10234⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6560 : Batch 6560 40 ⟨true,6522595497463,10234⟩ ⟨true,6563961530432,10354⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6600 : Batch 6600 40 ⟨true,6563961530432,10354⟩ ⟨true,6605245098610,10474⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6640 : Batch 6640 40 ⟨true,6605245098610,10474⟩ ⟨true,6646446751692,10594⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6680 : Batch 6680 40 ⟨true,6646446751692,10594⟩ ⟨true,6687567034793,10714⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6720 : Batch 6720 40 ⟨true,6687567034793,10714⟩ ⟨true,6728606488498,10834⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6760 : Batch 6760 40 ⟨true,6728606488498,10834⟩ ⟨true,6769565648911,10954⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6800 : Batch 6800 40 ⟨true,6769565648911,10954⟩ ⟨true,6810445047706,11074⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6840 : Batch 6840 40 ⟨true,6810445047706,11074⟩ ⟨true,6851245212195,11194⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6880 : Batch 6880 40 ⟨true,6851245212195,11194⟩ ⟨true,6891966665347,11314⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6920 : Batch 6920 40 ⟨true,6891966665347,11314⟩ ⟨true,6932609925881,11434⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6960 : Batch 6960 40 ⟨true,6932609925881,11434⟩ ⟨true,6973175508277,11559⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7000 : Batch 7000 40 ⟨true,6973175508277,11559⟩ ⟨true,7013663922841,11719⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7040 : Batch 7040 40 ⟨true,7013663922841,11719⟩ ⟨true,7054075675752,11879⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7080 : Batch 7080 40 ⟨true,7054075675752,11879⟩ ⟨true,7094411269113,12039⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7120 : Batch 7120 40 ⟨true,7094411269113,12039⟩ ⟨true,7134671200982,12199⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7160 : Batch 7160 40 ⟨true,7134671200982,12199⟩ ⟨true,7174855965439,12359⟩ :=
  batchOf (by decide +kernel)

theorem group6400 : Batch 6400 800 ⟨true,6356295560183,9754⟩ ⟨true,7174855965439,12359⟩ :=
  (compose (compose (compose (compose chunk6400 chunk6440) (compose chunk6480 (compose chunk6520 chunk6560))) (compose (compose chunk6600 chunk6640) (compose chunk6680 (compose chunk6720 chunk6760)))) (compose (compose (compose chunk6800 chunk6840) (compose chunk6880 (compose chunk6920 chunk6960))) (compose (compose chunk7000 chunk7040) (compose chunk7080 (compose chunk7120 chunk7160)))))

#print axioms group6400
end Energy
