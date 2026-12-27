import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run3200 : Checked 3200 50 := allOk (by decide +kernel)

private theorem run3250 : Checked 3250 50 := allOk (by decide +kernel)

private theorem run3300 : Checked 3300 50 := allOk (by decide +kernel)

private theorem run3350 : Checked 3350 50 := allOk (by decide +kernel)

private theorem run3400 : Checked 3400 50 := allOk (by decide +kernel)

private theorem run3450 : Checked 3450 50 := allOk (by decide +kernel)

private theorem run3500 : Checked 3500 50 := allOk (by decide +kernel)

private theorem run3550 : Checked 3550 50 := allOk (by decide +kernel)

private theorem run3600 : Checked 3600 50 := allOk (by decide +kernel)

private theorem run3650 : Checked 3650 50 := allOk (by decide +kernel)

private theorem run3700 : Checked 3700 50 := allOk (by decide +kernel)

private theorem run3750 : Checked 3750 50 := allOk (by decide +kernel)

private theorem run3800 : Checked 3800 50 := allOk (by decide +kernel)

private theorem run3850 : Checked 3850 50 := allOk (by decide +kernel)

private theorem run3900 : Checked 3900 50 := allOk (by decide +kernel)

private theorem run3950 : Checked 3950 50 := allOk (by decide +kernel)

theorem proof3200 : Checked 3200 800 :=
  (cat (cat (cat (cat run3200 run3250) (cat run3300 run3350)) (cat (cat run3400 run3450) (cat run3500 run3550))) (cat (cat (cat run3600 run3650) (cat run3700 run3750)) (cat (cat run3800 run3850) (cat run3900 run3950))))

#print axioms proof3200
end Energy
