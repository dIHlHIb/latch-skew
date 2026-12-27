import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter27512 :
    Part jitter 16 27512 (81448603209, 85664203683) (81620754565, 85832932303) := ⟨by decide +kernel⟩

theorem blockJitter27512 :
    Part jitter 16 27512 (81448603209, 85664203683) (81620754565, 85832932303) :=
  segJitter27512

#print axioms blockJitter27512
end Latch
