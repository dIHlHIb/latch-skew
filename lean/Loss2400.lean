import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run2400 : Checked 2400 50 := allOk (by decide +kernel)

private theorem run2450 : Checked 2450 50 := allOk (by decide +kernel)

private theorem run2500 : Checked 2500 50 := allOk (by decide +kernel)

private theorem run2550 : Checked 2550 50 := allOk (by decide +kernel)

private theorem run2600 : Checked 2600 50 := allOk (by decide +kernel)

private theorem run2650 : Checked 2650 50 := allOk (by decide +kernel)

private theorem run2700 : Checked 2700 50 := allOk (by decide +kernel)

private theorem run2750 : Checked 2750 50 := allOk (by decide +kernel)

private theorem run2800 : Checked 2800 50 := allOk (by decide +kernel)

private theorem run2850 : Checked 2850 50 := allOk (by decide +kernel)

private theorem run2900 : Checked 2900 50 := allOk (by decide +kernel)

private theorem run2950 : Checked 2950 50 := allOk (by decide +kernel)

private theorem run3000 : Checked 3000 50 := allOk (by decide +kernel)

private theorem run3050 : Checked 3050 50 := allOk (by decide +kernel)

private theorem run3100 : Checked 3100 50 := allOk (by decide +kernel)

private theorem run3150 : Checked 3150 50 := allOk (by decide +kernel)

theorem proof2400 : Checked 2400 800 :=
  (cat (cat (cat (cat run2400 run2450) (cat run2500 run2550)) (cat (cat run2600 run2650) (cat run2700 run2750))) (cat (cat (cat run2800 run2850) (cat run2900 run2950)) (cat (cat run3000 run3050) (cat run3100 run3150))))

#print axioms proof2400
end Energy
