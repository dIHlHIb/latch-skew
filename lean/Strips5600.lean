import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk5600 : Batch 5600 40 ⟨true,5504834060731,7660⟩ ⟨true,5548115356269,7740⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5640 : Batch 5640 40 ⟨true,5548115356269,7740⟩ ⟨true,5591332397151,7820⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5680 : Batch 5680 40 ⟨true,5591332397151,7820⟩ ⟨true,5634483348637,7900⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5720 : Batch 5720 40 ⟨true,5634483348637,7900⟩ ⟨true,5677566393676,7980⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5760 : Batch 5760 40 ⟨true,5677566393676,7980⟩ ⟨true,5720579733326,8060⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5800 : Batch 5800 40 ⟨true,5720579733326,8060⟩ ⟨true,5763521587107,8140⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5840 : Batch 5840 40 ⟨true,5763521587107,8140⟩ ⟨true,5806390193418,8220⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5880 : Batch 5880 40 ⟨true,5806390193418,8220⟩ ⟨true,5849183809872,8314⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5920 : Batch 5920 40 ⟨true,5849183809872,8314⟩ ⟨true,5891900713674,8434⟩ :=
  batchOf (by decide +kernel)

private theorem chunk5960 : Batch 5960 40 ⟨true,5891900713674,8434⟩ ⟨true,5934539201939,8554⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6000 : Batch 6000 40 ⟨true,5934539201939,8554⟩ ⟨true,5977097592034,8674⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6040 : Batch 6040 40 ⟨true,5977097592034,8674⟩ ⟨true,6019574221888,8794⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6080 : Batch 6080 40 ⟨true,6019574221888,8794⟩ ⟨true,6061967450306,8914⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6120 : Batch 6120 40 ⟨true,6061967450306,8914⟩ ⟨true,6104275657253,9034⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6160 : Batch 6160 40 ⟨true,6104275657253,9034⟩ ⟨true,6146497244131,9154⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6200 : Batch 6200 40 ⟨true,6146497244131,9154⟩ ⟨true,6188630980692,9274⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6240 : Batch 6240 40 ⟨true,6188630980692,9274⟩ ⟨true,6230677089616,9394⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6280 : Batch 6280 40 ⟨true,6230677089616,9394⟩ ⟨true,6272636164409,9514⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6320 : Batch 6320 40 ⟨true,6272636164409,9514⟩ ⟨true,6314508793477,9634⟩ :=
  batchOf (by decide +kernel)

private theorem chunk6360 : Batch 6360 40 ⟨true,6314508793477,9634⟩ ⟨true,6356295560183,9754⟩ :=
  batchOf (by decide +kernel)

theorem group5600 : Batch 5600 800 ⟨true,5504834060731,7660⟩ ⟨true,6356295560183,9754⟩ :=
  (compose (compose (compose (compose chunk5600 chunk5640) (compose chunk5680 (compose chunk5720 chunk5760))) (compose (compose chunk5800 chunk5840) (compose chunk5880 (compose chunk5920 chunk5960)))) (compose (compose (compose chunk6000 chunk6040) (compose chunk6080 (compose chunk6120 chunk6160))) (compose (compose chunk6200 chunk6240) (compose chunk6280 (compose chunk6320 chunk6360)))))

#print axioms group5600
end Energy
