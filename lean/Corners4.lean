import FaceCore

namespace Latch
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem mask32 : check (vertex 32 5) 220 holds = true := by decide +kernel
#print axioms mask32

theorem mask33 : check (vertex 33 5) 220 holds = true := by decide +kernel
#print axioms mask33

theorem mask34 : check (vertex 34 5) 220 holds = true := by decide +kernel
#print axioms mask34

theorem mask35 : check (vertex 35 5) 220 holds = true := by decide +kernel
#print axioms mask35

theorem mask36 : check (vertex 36 5) 220 holds = true := by decide +kernel
#print axioms mask36

theorem mask37 : check (vertex 37 5) 220 holds = true := by decide +kernel
#print axioms mask37

theorem mask38 : check (vertex 38 5) 220 holds = true := by decide +kernel
#print axioms mask38

theorem mask39 : check (vertex 39 5) 220 holds = true := by decide +kernel
#print axioms mask39
end Latch
