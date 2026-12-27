import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run8000 : Checked 8000 50 := allOk (by decide +kernel)

private theorem run8050 : Checked 8050 50 := allOk (by decide +kernel)

private theorem run8100 : Checked 8100 50 := allOk (by decide +kernel)

private theorem run8150 : Checked 8150 50 := allOk (by decide +kernel)

private theorem run8200 : Checked 8200 50 := allOk (by decide +kernel)

private theorem run8250 : Checked 8250 50 := allOk (by decide +kernel)

private theorem run8300 : Checked 8300 50 := allOk (by decide +kernel)

private theorem run8350 : Checked 8350 50 := allOk (by decide +kernel)

private theorem run8400 : Checked 8400 50 := allOk (by decide +kernel)

private theorem run8450 : Checked 8450 50 := allOk (by decide +kernel)

private theorem run8500 : Checked 8500 50 := allOk (by decide +kernel)

private theorem run8550 : Checked 8550 50 := allOk (by decide +kernel)

private theorem run8600 : Checked 8600 50 := allOk (by decide +kernel)

private theorem run8650 : Checked 8650 50 := allOk (by decide +kernel)

private theorem run8700 : Checked 8700 50 := allOk (by decide +kernel)

private theorem run8750 : Checked 8750 50 := allOk (by decide +kernel)

theorem proof8000 : Checked 8000 800 :=
  (cat (cat (cat (cat run8000 run8050) (cat run8100 run8150)) (cat (cat run8200 run8250) (cat run8300 run8350))) (cat (cat (cat run8400 run8450) (cat run8500 run8550)) (cat (cat run8600 run8650) (cat run8700 run8750))))

#print axioms proof8000
end Energy
