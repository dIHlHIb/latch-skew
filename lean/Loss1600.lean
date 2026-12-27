import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run1600 : Checked 1600 50 := allOk (by decide +kernel)

private theorem run1650 : Checked 1650 50 := allOk (by decide +kernel)

private theorem run1700 : Checked 1700 50 := allOk (by decide +kernel)

private theorem run1750 : Checked 1750 50 := allOk (by decide +kernel)

private theorem run1800 : Checked 1800 50 := allOk (by decide +kernel)

private theorem run1850 : Checked 1850 50 := allOk (by decide +kernel)

private theorem run1900 : Checked 1900 50 := allOk (by decide +kernel)

private theorem run1950 : Checked 1950 50 := allOk (by decide +kernel)

private theorem run2000 : Checked 2000 50 := allOk (by decide +kernel)

private theorem run2050 : Checked 2050 50 := allOk (by decide +kernel)

private theorem run2100 : Checked 2100 50 := allOk (by decide +kernel)

private theorem run2150 : Checked 2150 50 := allOk (by decide +kernel)

private theorem run2200 : Checked 2200 50 := allOk (by decide +kernel)

private theorem run2250 : Checked 2250 50 := allOk (by decide +kernel)

private theorem run2300 : Checked 2300 50 := allOk (by decide +kernel)

private theorem run2350 : Checked 2350 50 := allOk (by decide +kernel)

theorem proof1600 : Checked 1600 800 :=
  (cat (cat (cat (cat run1600 run1650) (cat run1700 run1750)) (cat (cat run1800 run1850) (cat run1900 run1950))) (cat (cat (cat run2000 run2050) (cat run2100 run2150)) (cat (cat run2200 run2250) (cat run2300 run2350))))

#print axioms proof1600
end Energy
