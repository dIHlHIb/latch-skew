import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk2400 : Batch 2400 40 ⟨true,1991048108045,1200⟩ ⟨true,2033756004369,1320⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2440 : Batch 2440 40 ⟨true,2033756004369,1320⟩ ⟨true,2076537427273,1420⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2480 : Batch 2480 40 ⟨true,2076537427273,1420⟩ ⟨true,2119390941131,1500⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2520 : Batch 2520 40 ⟨true,2119390941131,1500⟩ ⟨true,2162315094506,1580⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2560 : Batch 2560 40 ⟨true,2162315094506,1580⟩ ⟨true,2205308420388,1660⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2600 : Batch 2600 40 ⟨true,2205308420388,1660⟩ ⟨true,2248369436449,1740⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2640 : Batch 2640 40 ⟨true,2248369436449,1740⟩ ⟨true,2291496645291,1820⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2680 : Batch 2680 40 ⟨true,2291496645291,1820⟩ ⟨true,2334688534716,1900⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2720 : Batch 2720 40 ⟨true,2334688534716,1900⟩ ⟨true,2377943577985,1980⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2760 : Batch 2760 40 ⟨true,2377943577985,1980⟩ ⟨true,2421260234105,2060⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2800 : Batch 2800 40 ⟨true,2421260234105,2060⟩ ⟨true,2464636948113,2140⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2840 : Batch 2840 40 ⟨true,2464636948113,2140⟩ ⟨true,2508072151382,2220⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2880 : Batch 2880 40 ⟨true,2508072151382,2220⟩ ⟨true,2551564261898,2300⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2920 : Batch 2920 40 ⟨true,2551564261898,2300⟩ ⟨true,2595111684592,2380⟩ :=
  batchOf (by decide +kernel)

private theorem chunk2960 : Batch 2960 40 ⟨true,2595111684592,2380⟩ ⟨true,2638712811645,2460⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3000 : Batch 3000 40 ⟨true,2638712811645,2460⟩ ⟨true,2682366022809,2540⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3040 : Batch 3040 40 ⟨true,2682366022809,2540⟩ ⟨true,2726069685746,2620⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3080 : Batch 3080 40 ⟨true,2726069685746,2620⟩ ⟨true,2769822156358,2700⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3120 : Batch 3120 40 ⟨true,2769822156358,2700⟩ ⟨true,2813621779135,2780⟩ :=
  batchOf (by decide +kernel)

private theorem chunk3160 : Batch 3160 40 ⟨true,2813621779135,2780⟩ ⟨true,2857466887506,2860⟩ :=
  batchOf (by decide +kernel)

theorem group2400 : Batch 2400 800 ⟨true,1991048108045,1200⟩ ⟨true,2857466887506,2860⟩ :=
  (compose (compose (compose (compose chunk2400 chunk2440) (compose chunk2480 (compose chunk2520 chunk2560))) (compose (compose chunk2600 chunk2640) (compose chunk2680 (compose chunk2720 chunk2760)))) (compose (compose (compose chunk2800 chunk2840) (compose chunk2880 (compose chunk2920 chunk2960))) (compose (compose chunk3000 chunk3040) (compose chunk3080 (compose chunk3120 chunk3160)))))

#print axioms group2400
end Energy
