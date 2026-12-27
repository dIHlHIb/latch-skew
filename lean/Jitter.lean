import Part
import Jitter5112
import Jitter6712
import Jitter8312
import Jitter9912
import Jitter11512
import Jitter13112
import Jitter14712
import Jitter16312
import Jitter17912
import Jitter19512
import Jitter21112
import Jitter22712
import Jitter24312
import Jitter25912
import Jitter27512

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem checkedJitter : check jitter 27528 flips = true := by
  have e : Part jitter 27528 0 (0, 0) (81620754565, 85832932303) :=
    (chain (chain (chain (chain waitJitter blockJitter5112) (chain blockJitter6712 blockJitter8312)) (chain (chain blockJitter9912 blockJitter11512) (chain blockJitter13112 blockJitter14712))) (chain (chain (chain blockJitter16312 blockJitter17912) (chain blockJitter19512 blockJitter21112)) (chain (chain blockJitter22712 blockJitter24312) (chain blockJitter25912 blockJitter27512))))
  apply accepts e
  decide +kernel

#print axioms checkedJitter
end Latch
