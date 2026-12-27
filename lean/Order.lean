import Part
import Order0
import Order1600
import Order3200
import Order4800
import Order20480
import Order22080
import Order23680
import Order25280
import Order26880
import Order28480
import Order30080
import Order31680
import Order33280
import Order34880

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem checkedOrder : check (aligned 1280 true 413) 35840 lead = true := by
  have e : Part (aligned 1280 true 413) 35840 0 (0, 0) (51812625968, 44523828330) :=
    (chain (chain (chain blockOrder0 (chain blockOrder1600 blockOrder3200)) (chain (chain blockOrder4800 waitOrder) (chain blockOrder20480 blockOrder22080))) (chain (chain (chain blockOrder23680 blockOrder25280) (chain blockOrder26880 blockOrder28480)) (chain (chain blockOrder30080 blockOrder31680) (chain blockOrder33280 blockOrder34880))))
  apply accepts e
  decide +kernel

#print axioms checkedOrder
end Latch
