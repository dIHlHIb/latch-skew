import FaceCore

namespace Latch
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem mask24 : check (vertex 24 5) 220 holds = true := by decide +kernel
#print axioms mask24

theorem mask25 : check (vertex 25 5) 220 holds = true := by decide +kernel
#print axioms mask25

theorem mask26 : check (vertex 26 5) 220 holds = true := by decide +kernel
#print axioms mask26

theorem mask27 : check (vertex 27 5) 220 holds = true := by decide +kernel
#print axioms mask27

theorem mask28 : check (vertex 28 5) 220 holds = true := by decide +kernel
#print axioms mask28

theorem mask29 : check (vertex 29 5) 220 holds = true := by decide +kernel
#print axioms mask29

theorem mask30 : check (vertex 30 5) 220 holds = true := by decide +kernel
#print axioms mask30

theorem mask31 : check (vertex 31 5) 220 holds = true := by decide +kernel
#print axioms mask31
end Latch
