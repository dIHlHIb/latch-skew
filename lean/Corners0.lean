import FaceCore

namespace Latch
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem mask0 : check (vertex 0 5) 220 holds = true := by decide +kernel
#print axioms mask0

theorem mask1 : check (vertex 1 5) 220 holds = true := by decide +kernel
#print axioms mask1

theorem mask2 : check (vertex 2 5) 220 holds = true := by decide +kernel
#print axioms mask2

theorem mask3 : check (vertex 3 5) 220 holds = true := by decide +kernel
#print axioms mask3

theorem mask4 : check (vertex 4 5) 220 holds = true := by decide +kernel
#print axioms mask4

theorem mask5 : check (vertex 5 5) 220 holds = true := by decide +kernel
#print axioms mask5

theorem mask6 : check (vertex 6 5) 220 holds = true := by decide +kernel
#print axioms mask6

theorem mask7 : check (vertex 7 5) 220 holds = true := by decide +kernel
#print axioms mask7
end Latch
