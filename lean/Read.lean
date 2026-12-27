import Experiments
import Jitter
namespace Latch

theorem interior413 (T : Nat) (ht : 0 < T) (θ : Parameters (jitterGrid T ht).U 321 379)
    (r : Links) (hr : ∀ i, (r i).within (16*T))
    (k : Nat) (hk : 27528 ≤ k) (i : Bool) :
    4*(jitterGrid T ht).U ≤ 5 * (testBox T ht θ r hr).euler (k*T) i :=
  box413 checkedJitter T ht θ r hr k hk i

-- Read at 100 ps, 500 or 32,000 outer ticks respectively.
theorem read413 (T : Nat) (ht : 0 < T) :
    (∀ (m : Nat), m < 64 → ∀ (θ : Parameters (vertexGrid m T ht).U 380 320) (i : Bool),
      5 * (corner T ht m θ).euler (500*T) i ≤ (vertexGrid m T ht).U) ∧
    (∀ (θ : Parameters (jitterGrid T ht).U 321 379)
       (r : Links) (hr : ∀ i, (r i).within (16*T)) (i : Bool),
      4*(jitterGrid T ht).U ≤ 5 * (testBox T ht θ r hr).euler (32000*T) i) :=
  ⟨fun m hm θ => vertices413 T ht m hm θ 500 (by decide),
   fun θ r hr => interior413 T ht θ r hr 32000 (by decide)⟩

def insideRun (T : Nat) (ht : 0 < T) :=
  testBox T ht (centre _) (centreOffsets T) (fun i => (inside T ht i).1)

theorem exampleFlip (T : Nat) (ht : 0 < T) (i : Bool) :
    4*(jitterGrid T ht).U ≤ 5 * (insideRun T ht).euler (32000*T) i :=
  (read413 T ht).2 _ _ _ i

def worst {p : Setup} (q : Grid p) : Parameters q.U 380 320 where
  a := fun _ => q.B*32000000000
  b := fun _ => q.B*38000000000
  drive := by intro i; have := q.bp; simp only [interval,Grid.U,V]; omega
  restore := by intro i; have := q.bp; simp only [interval,Grid.U,V]; omega

example (i : Bool) :
    5 * (corner 1 (by decide) 63 (worst _)).euler 500 i ≤ (vertexGrid 63 1 (by decide)).U :=
  (read413 1 (by decide)).1 63 (by decide) (worst _) i

example (i : Bool) :
    4*(jitterGrid 1 (by decide)).U ≤ 5 * (insideRun 1 (by decide)).euler 32000 i :=
  exampleFlip 1 (by decide) i

#print axioms interior413
#print axioms read413
#print axioms exampleFlip
end Latch
