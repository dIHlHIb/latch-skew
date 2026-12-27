import Persistence
import SameRun
import TenThousand
namespace Latch

theorem mainTheorem : Benchmark 10000 := collected Draws.series

theorem examples :
    Realized (cornerSystem 63 adverseFour) true ∧
    Realized (sampleSystem 0 adverseFour) true ∧
    Realized (boxSystem midFour midSix) false ∧
    Realized (cappedSystem adverseFour maxSix midSix) true :=
  ⟨realize (mainTheorem.1 63 (by decide) adverseFour),
   realize (mainTheorem.2.1 0 (by decide) adverseFour),
   realize (mainTheorem.2.2.1 midFour midSix),
   realize (mainTheorem.2.2.2 adverseFour maxSix midSix)⟩

theorem persistence :
    (∀ m, m < 64 → ∀ θ, Stays (cornerSystem m θ) 44000 true) ∧
    (∀ n, n < 10000 → ∀ θ, Stays (sampleSystem n θ) 88651 true) ∧
    (∀ θ r, Stays (boxSystem θ r) 86025 false) ∧
    (∀ θ c r, Stays (cappedSystem θ c r) 88651 true) :=
  ⟨stayCorner,fun n h => staySample n (Draws.allDraws n h),stayInterior,stayCapped⟩

#print axioms persistence
#print axioms mainTheorem
#print axioms examples
end Latch
