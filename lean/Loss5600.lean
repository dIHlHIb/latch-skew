import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run5600 : Checked 5600 50 := allOk (by decide +kernel)

private theorem run5650 : Checked 5650 50 := allOk (by decide +kernel)

private theorem run5700 : Checked 5700 50 := allOk (by decide +kernel)

private theorem run5750 : Checked 5750 50 := allOk (by decide +kernel)

private theorem run5800 : Checked 5800 50 := allOk (by decide +kernel)

private theorem run5850 : Checked 5850 50 := allOk (by decide +kernel)

private theorem run5900 : Checked 5900 50 := allOk (by decide +kernel)

private theorem run5950 : Checked 5950 50 := allOk (by decide +kernel)

private theorem run6000 : Checked 6000 50 := allOk (by decide +kernel)

private theorem run6050 : Checked 6050 50 := allOk (by decide +kernel)

private theorem run6100 : Checked 6100 50 := allOk (by decide +kernel)

private theorem run6150 : Checked 6150 50 := allOk (by decide +kernel)

private theorem run6200 : Checked 6200 50 := allOk (by decide +kernel)

private theorem run6250 : Checked 6250 50 := allOk (by decide +kernel)

private theorem run6300 : Checked 6300 50 := allOk (by decide +kernel)

private theorem run6350 : Checked 6350 50 := allOk (by decide +kernel)

theorem proof5600 : Checked 5600 800 :=
  (cat (cat (cat (cat run5600 run5650) (cat run5700 run5750)) (cat (cat run5800 run5850) (cat run5900 run5950))) (cat (cat (cat run6000 run6050) (cat run6100 run6150)) (cat (cat run6200 run6250) (cat run6300 run6350))))

#print axioms proof5600
end Energy
