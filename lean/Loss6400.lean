import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run6400 : Checked 6400 50 := allOk (by decide +kernel)

private theorem run6450 : Checked 6450 50 := allOk (by decide +kernel)

private theorem run6500 : Checked 6500 50 := allOk (by decide +kernel)

private theorem run6550 : Checked 6550 50 := allOk (by decide +kernel)

private theorem run6600 : Checked 6600 50 := allOk (by decide +kernel)

private theorem run6650 : Checked 6650 50 := allOk (by decide +kernel)

private theorem run6700 : Checked 6700 50 := allOk (by decide +kernel)

private theorem run6750 : Checked 6750 50 := allOk (by decide +kernel)

private theorem run6800 : Checked 6800 50 := allOk (by decide +kernel)

private theorem run6850 : Checked 6850 50 := allOk (by decide +kernel)

private theorem run6900 : Checked 6900 50 := allOk (by decide +kernel)

private theorem run6950 : Checked 6950 50 := allOk (by decide +kernel)

private theorem run7000 : Checked 7000 50 := allOk (by decide +kernel)

private theorem run7050 : Checked 7050 50 := allOk (by decide +kernel)

private theorem run7100 : Checked 7100 50 := allOk (by decide +kernel)

private theorem run7150 : Checked 7150 50 := allOk (by decide +kernel)

theorem proof6400 : Checked 6400 800 :=
  (cat (cat (cat (cat run6400 run6450) (cat run6500 run6550)) (cat (cat run6600 run6650) (cat run6700 run6750))) (cat (cat (cat run6800 run6850) (cat run6900 run6950)) (cat (cat run7000 run7050) (cat run7100 run7150))))

#print axioms proof6400
end Energy
