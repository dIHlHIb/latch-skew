import FaceCore

namespace Latch
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem mask8 : check (vertex 8 5) 220 holds = true := by decide +kernel
#print axioms mask8

theorem mask9 : check (vertex 9 5) 220 holds = true := by decide +kernel
#print axioms mask9

theorem mask10 : check (vertex 10 5) 220 holds = true := by decide +kernel
#print axioms mask10

theorem mask11 : check (vertex 11 5) 220 holds = true := by decide +kernel
#print axioms mask11

theorem mask12 : check (vertex 12 5) 220 holds = true := by decide +kernel
#print axioms mask12

theorem mask13 : check (vertex 13 5) 220 holds = true := by decide +kernel
#print axioms mask13

theorem mask14 : check (vertex 14 5) 220 holds = true := by decide +kernel
#print axioms mask14

theorem mask15 : check (vertex 15 5) 220 holds = true := by decide +kernel
#print axioms mask15
end Latch
