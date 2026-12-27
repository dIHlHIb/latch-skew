import Scalar
namespace Energy
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem run8800 : Checked 8800 50 := allOk (by decide +kernel)

private theorem run8850 : Checked 8850 50 := allOk (by decide +kernel)

private theorem run8900 : Checked 8900 50 := allOk (by decide +kernel)

private theorem run8950 : Checked 8950 50 := allOk (by decide +kernel)

private theorem run9000 : Checked 9000 50 := allOk (by decide +kernel)

private theorem run9050 : Checked 9050 50 := allOk (by decide +kernel)

private theorem run9100 : Checked 9100 50 := allOk (by decide +kernel)

private theorem run9150 : Checked 9150 50 := allOk (by decide +kernel)

private theorem run9200 : Checked 9200 50 := allOk (by decide +kernel)

private theorem run9250 : Checked 9250 50 := allOk (by decide +kernel)

private theorem run9300 : Checked 9300 50 := allOk (by decide +kernel)

private theorem run9350 : Checked 9350 10 := allOk (by decide +kernel)

theorem proof8800 : Checked 8800 560 :=
  (cat (cat (cat run8800 (cat run8850 run8900)) (cat run8950 (cat run9000 run9050))) (cat (cat run9100 (cat run9150 run9200)) (cat run9250 (cat run9300 run9350))))

#print axioms proof8800
end Energy
