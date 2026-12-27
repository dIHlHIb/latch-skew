import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run4000 : Checked 4000 50 := allOk (by decide +kernel)

private theorem run4050 : Checked 4050 50 := allOk (by decide +kernel)

private theorem run4100 : Checked 4100 50 := allOk (by decide +kernel)

private theorem run4150 : Checked 4150 50 := allOk (by decide +kernel)

private theorem run4200 : Checked 4200 50 := allOk (by decide +kernel)

private theorem run4250 : Checked 4250 50 := allOk (by decide +kernel)

private theorem run4300 : Checked 4300 50 := allOk (by decide +kernel)

private theorem run4350 : Checked 4350 50 := allOk (by decide +kernel)

private theorem run4400 : Checked 4400 50 := allOk (by decide +kernel)

private theorem run4450 : Checked 4450 50 := allOk (by decide +kernel)

private theorem run4500 : Checked 4500 50 := allOk (by decide +kernel)

private theorem run4550 : Checked 4550 50 := allOk (by decide +kernel)

private theorem run4600 : Checked 4600 50 := allOk (by decide +kernel)

private theorem run4650 : Checked 4650 50 := allOk (by decide +kernel)

private theorem run4700 : Checked 4700 50 := allOk (by decide +kernel)

private theorem run4750 : Checked 4750 50 := allOk (by decide +kernel)

theorem proof4000 : Checked 4000 800 :=
  (cat (cat (cat (cat run4000 run4050) (cat run4100 run4150)) (cat (cat run4200 run4250) (cat run4300 run4350))) (cat (cat (cat run4400 run4450) (cat run4500 run4550)) (cat (cat run4600 run4650) (cat run4700 run4750))))

#print axioms proof4000
end Energy
