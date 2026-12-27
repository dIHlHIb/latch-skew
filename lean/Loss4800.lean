import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run4800 : Checked 4800 50 := allOk (by decide +kernel)

private theorem run4850 : Checked 4850 50 := allOk (by decide +kernel)

private theorem run4900 : Checked 4900 50 := allOk (by decide +kernel)

private theorem run4950 : Checked 4950 50 := allOk (by decide +kernel)

private theorem run5000 : Checked 5000 50 := allOk (by decide +kernel)

private theorem run5050 : Checked 5050 50 := allOk (by decide +kernel)

private theorem run5100 : Checked 5100 50 := allOk (by decide +kernel)

private theorem run5150 : Checked 5150 50 := allOk (by decide +kernel)

private theorem run5200 : Checked 5200 50 := allOk (by decide +kernel)

private theorem run5250 : Checked 5250 50 := allOk (by decide +kernel)

private theorem run5300 : Checked 5300 50 := allOk (by decide +kernel)

private theorem run5350 : Checked 5350 50 := allOk (by decide +kernel)

private theorem run5400 : Checked 5400 50 := allOk (by decide +kernel)

private theorem run5450 : Checked 5450 50 := allOk (by decide +kernel)

private theorem run5500 : Checked 5500 50 := allOk (by decide +kernel)

private theorem run5550 : Checked 5550 50 := allOk (by decide +kernel)

theorem proof4800 : Checked 4800 800 :=
  (cat (cat (cat (cat run4800 run4850) (cat run4900 run4950)) (cat (cat run5000 run5050) (cat run5100 run5150))) (cat (cat (cat run5200 run5250) (cat run5300 run5350)) (cat (cat run5400 run5450) (cat run5500 run5550))))

#print axioms proof4800
end Energy
