import FaceCore

namespace Latch
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem mask16 : check (vertex 16 5) 220 holds = true := by decide +kernel
#print axioms mask16

theorem mask17 : check (vertex 17 5) 220 holds = true := by decide +kernel
#print axioms mask17

theorem mask18 : check (vertex 18 5) 220 holds = true := by decide +kernel
#print axioms mask18

theorem mask19 : check (vertex 19 5) 220 holds = true := by decide +kernel
#print axioms mask19

theorem mask20 : check (vertex 20 5) 220 holds = true := by decide +kernel
#print axioms mask20

theorem mask21 : check (vertex 21 5) 220 holds = true := by decide +kernel
#print axioms mask21

theorem mask22 : check (vertex 22 5) 220 holds = true := by decide +kernel
#print axioms mask22

theorem mask23 : check (vertex 23 5) 220 holds = true := by decide +kernel
#print axioms mask23
end Latch
