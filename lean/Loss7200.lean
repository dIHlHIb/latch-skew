import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run7200 : Checked 7200 50 := allOk (by decide +kernel)

private theorem run7250 : Checked 7250 50 := allOk (by decide +kernel)

private theorem run7300 : Checked 7300 50 := allOk (by decide +kernel)

private theorem run7350 : Checked 7350 50 := allOk (by decide +kernel)

private theorem run7400 : Checked 7400 50 := allOk (by decide +kernel)

private theorem run7450 : Checked 7450 50 := allOk (by decide +kernel)

private theorem run7500 : Checked 7500 50 := allOk (by decide +kernel)

private theorem run7550 : Checked 7550 50 := allOk (by decide +kernel)

private theorem run7600 : Checked 7600 50 := allOk (by decide +kernel)

private theorem run7650 : Checked 7650 50 := allOk (by decide +kernel)

private theorem run7700 : Checked 7700 50 := allOk (by decide +kernel)

private theorem run7750 : Checked 7750 50 := allOk (by decide +kernel)

private theorem run7800 : Checked 7800 50 := allOk (by decide +kernel)

private theorem run7850 : Checked 7850 50 := allOk (by decide +kernel)

private theorem run7900 : Checked 7900 50 := allOk (by decide +kernel)

private theorem run7950 : Checked 7950 50 := allOk (by decide +kernel)

theorem proof7200 : Checked 7200 800 :=
  (cat (cat (cat (cat run7200 run7250) (cat run7300 run7350)) (cat (cat run7400 run7450) (cat run7500 run7550))) (cat (cat (cat run7600 run7650) (cat run7700 run7750)) (cat (cat run7800 run7850) (cat run7900 run7950))))

#print axioms proof7200
end Energy
