import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk3200 : Batch 3200 40 ⟨true,2857466887506,2860⟩ ⟨true,2901355804193,2940⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3240 : Batch 3240 40 ⟨true,2901355804193,2940⟩ ⟨true,2945286841571,3020⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3280 : Batch 3280 40 ⟨true,2945286841571,3020⟩ ⟨true,2989258302049,3100⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3320 : Batch 3320 40 ⟨true,2989258302049,3100⟩ ⟨true,3033268478433,3180⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3360 : Batch 3360 40 ⟨true,3033268478433,3180⟩ ⟨true,3077315654309,3260⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3400 : Batch 3400 40 ⟨true,3077315654309,3260⟩ ⟨true,3121398104428,3340⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3440 : Batch 3440 40 ⟨true,3121398104428,3340⟩ ⟨true,3165514095102,3420⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3480 : Batch 3480 40 ⟨true,3165514095102,3420⟩ ⟨true,3209661884594,3500⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3520 : Batch 3520 40 ⟨true,3209661884594,3500⟩ ⟨true,3253839723526,3580⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3560 : Batch 3560 40 ⟨true,3253839723526,3580⟩ ⟨true,3298045855278,3660⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3600 : Batch 3600 40 ⟨true,3298045855278,3660⟩ ⟨true,3342278516399,3740⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3640 : Batch 3640 40 ⟨true,3342278516399,3740⟩ ⟨true,3386535937017,3820⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3680 : Batch 3680 40 ⟨true,3386535937017,3820⟩ ⟨true,3430816341277,3900⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3720 : Batch 3720 40 ⟨true,3430816341277,3900⟩ ⟨true,3475117947726,3980⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3760 : Batch 3760 40 ⟨true,3475117947726,3980⟩ ⟨true,3519438969770,4060⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3800 : Batch 3800 40 ⟨true,3519438969770,4060⟩ ⟨true,3563777616087,4140⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3840 : Batch 3840 40 ⟨true,3563777616087,4140⟩ ⟨true,3608132091060,4220⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3880 : Batch 3880 40 ⟨true,3608132091060,4220⟩ ⟨true,3652500595216,4300⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3920 : Batch 3920 40 ⟨true,3652500595216,4300⟩ ⟨true,3696881325639,4380⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3960 : Batch 3960 40 ⟨true,3696881325639,4380⟩ ⟨true,3741272476442,4460⟩ :=
  batchOf (by decide +kernel)

theorem group3200 : Batch 3200 800 ⟨true,2857466887506,2860⟩ ⟨true,3741272476442,4460⟩ :=
  (compose (compose (compose (compose chunk3200 chunk3240) (compose chunk3280 (compose chunk3320 chunk3360))) (compose (compose chunk3400 chunk3440) (compose chunk3480 (compose chunk3520 chunk3560)))) (compose (compose (compose chunk3600 chunk3640) (compose chunk3680 (compose chunk3720 chunk3760))) (compose (compose chunk3800 chunk3840) (compose chunk3880 (compose chunk3920 chunk3960)))))

#print axioms group3200
end Energy
