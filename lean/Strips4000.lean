import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk4000 : Batch 4000 40 ⟨true,3741272476442,4460⟩ ⟨true,3785672239184,4540⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4040 : Batch 4040 40 ⟨true,3785672239184,4540⟩ ⟨true,3830078803316,4620⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4080 : Batch 4080 40 ⟨true,3830078803316,4620⟩ ⟨true,3874490356621,4700⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4120 : Batch 4120 40 ⟨true,3874490356621,4700⟩ ⟨true,3918905085662,4780⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4160 : Batch 4160 40 ⟨true,3918905085662,4780⟩ ⟨true,3963321176219,4860⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4200 : Batch 4200 40 ⟨true,3963321176219,4860⟩ ⟨true,4007736813744,4940⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4240 : Batch 4240 40 ⟨true,4007736813744,4940⟩ ⟨true,4052150183799,5020⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4280 : Batch 4280 40 ⟨true,4052150183799,5020⟩ ⟨true,4096559472501,5100⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4320 : Batch 4320 40 ⟨true,4096559472501,5100⟩ ⟨true,4140962866965,5180⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4360 : Batch 4360 40 ⟨true,4140962866965,5180⟩ ⟨true,4185358555756,5260⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4400 : Batch 4400 40 ⟨true,4185358555756,5260⟩ ⟨true,4229744729315,5340⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4440 : Batch 4440 40 ⟨true,4229744729315,5340⟩ ⟨true,4274119580419,5420⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4480 : Batch 4480 40 ⟨true,4274119580419,5420⟩ ⟨true,4318481304623,5500⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4520 : Batch 4520 40 ⟨true,4318481304623,5500⟩ ⟨true,4362828100669,5580⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4560 : Batch 4560 40 ⟨true,4362828100669,5580⟩ ⟨true,4407158170954,5660⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4600 : Batch 4600 40 ⟨true,4407158170954,5660⟩ ⟨true,4451469721949,5740⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4640 : Batch 4640 40 ⟨true,4451469721949,5740⟩ ⟨true,4495760964641,5820⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4680 : Batch 4680 40 ⟨true,4495760964641,5820⟩ ⟨true,4540030114952,5900⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4720 : Batch 4720 40 ⟨true,4540030114952,5900⟩ ⟨true,4584275394169,5980⟩ :=
  batchOf (by decide +kernel)

private theorem chunk4760 : Batch 4760 40 ⟨true,4584275394169,5980⟩ ⟨true,4628495029373,6060⟩ :=
  batchOf (by decide +kernel)

theorem group4000 : Batch 4000 800 ⟨true,3741272476442,4460⟩ ⟨true,4628495029373,6060⟩ :=
  (compose (compose (compose (compose chunk4000 chunk4040) (compose chunk4080 (compose chunk4120 chunk4160))) (compose (compose chunk4200 chunk4240) (compose chunk4280 (compose chunk4320 chunk4360)))) (compose (compose (compose chunk4400 chunk4440) (compose chunk4480 (compose chunk4520 chunk4560))) (compose (compose chunk4600 chunk4640) (compose chunk4680 (compose chunk4720 chunk4760)))))

#print axioms group4000
end Energy
