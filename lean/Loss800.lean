import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run800 : Checked 800 50 := allOk (by decide +kernel)

private theorem run850 : Checked 850 50 := allOk (by decide +kernel)

private theorem run900 : Checked 900 50 := allOk (by decide +kernel)

private theorem run950 : Checked 950 50 := allOk (by decide +kernel)

private theorem run1000 : Checked 1000 50 := allOk (by decide +kernel)

private theorem run1050 : Checked 1050 50 := allOk (by decide +kernel)

private theorem run1100 : Checked 1100 50 := allOk (by decide +kernel)

private theorem run1150 : Checked 1150 50 := allOk (by decide +kernel)

private theorem run1200 : Checked 1200 50 := allOk (by decide +kernel)

private theorem run1250 : Checked 1250 50 := allOk (by decide +kernel)

private theorem run1300 : Checked 1300 50 := allOk (by decide +kernel)

private theorem run1350 : Checked 1350 50 := allOk (by decide +kernel)

private theorem run1400 : Checked 1400 50 := allOk (by decide +kernel)

private theorem run1450 : Checked 1450 50 := allOk (by decide +kernel)

private theorem run1500 : Checked 1500 50 := allOk (by decide +kernel)

private theorem run1550 : Checked 1550 50 := allOk (by decide +kernel)

theorem proof800 : Checked 800 800 :=
  (cat (cat (cat (cat run800 run850) (cat run900 run950)) (cat (cat run1000 run1050) (cat run1100 run1150))) (cat (cat (cat run1200 run1250) (cat run1300 run1350)) (cat (cat run1400 run1450) (cat run1500 run1550))))

#print axioms proof800
end Energy
