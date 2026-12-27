import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run0 : Checked 0 50 := allOk (by decide +kernel)

private theorem run50 : Checked 50 50 := allOk (by decide +kernel)

private theorem run100 : Checked 100 50 := allOk (by decide +kernel)

private theorem run150 : Checked 150 50 := allOk (by decide +kernel)

private theorem run200 : Checked 200 50 := allOk (by decide +kernel)

private theorem run250 : Checked 250 50 := allOk (by decide +kernel)

private theorem run300 : Checked 300 50 := allOk (by decide +kernel)

private theorem run350 : Checked 350 50 := allOk (by decide +kernel)

private theorem run400 : Checked 400 50 := allOk (by decide +kernel)

private theorem run450 : Checked 450 50 := allOk (by decide +kernel)

private theorem run500 : Checked 500 50 := allOk (by decide +kernel)

private theorem run550 : Checked 550 50 := allOk (by decide +kernel)

private theorem run600 : Checked 600 50 := allOk (by decide +kernel)

private theorem run650 : Checked 650 50 := allOk (by decide +kernel)

private theorem run700 : Checked 700 50 := allOk (by decide +kernel)

private theorem run750 : Checked 750 50 := allOk (by decide +kernel)

theorem proof0 : Checked 0 800 :=
  (cat (cat (cat (cat run0 run50) (cat run100 run150)) (cat (cat run200 run250) (cat run300 run350))) (cat (cat (cat run400 run450) (cat run500 run550)) (cat (cat run600 run650) (cat run700 run750))))

#print axioms proof0
end Energy
