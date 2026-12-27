import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segOrder4800 :
    Part (aligned 1280 true 413) 50 4800 (3687, 4800) (3687, 4850) := ⟨by decide +kernel⟩

private theorem segOrder4850 :
    Part (aligned 1280 true 413) 50 4850 (3687, 4850) (3687, 4900) := ⟨by decide +kernel⟩

private theorem segOrder4900 :
    Part (aligned 1280 true 413) 16 4900 (3687, 4900) (3687, 4916) := ⟨by decide +kernel⟩

theorem blockOrder4800 :
    Part (aligned 1280 true 413) 116 4800 (3687, 4800) (3687, 4916) :=
  (chain segOrder4800 (chain segOrder4850 segOrder4900))

#print axioms blockOrder4800
end Latch
