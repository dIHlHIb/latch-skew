import Segments
namespace Latch

-- Keep composed checks abstract during elaboration.
structure Part (p : Setup) (n k : Nat) (x y : Pair) : Prop where
  ok : replay p n k x = some y

theorem chain {p : Setup} {n k m : Nat} {x y z : Pair}
    (h : Part p n k x y) (g : Part p m (k+n) y z) : Part p (n+m) k x z :=
  ⟨append h.ok g.ok⟩

theorem accepts {p : Setup} {n : Nat} {y : Pair} {goal : Pair → Bool}
    (h : Part p n 0 (0,0) y) (e : goal y = true) : check p n goal = true := by
  rw [check,h.ok]
  exact e

theorem waitJitter : Part jitter 5112 0 (0,0) (0,0) := ⟨quietJitter⟩
theorem waitOrder :
    Part (aligned 1280 true 413) 15564 4916 (3687,4916) (3687,4916) := ⟨quietOrder⟩

#print axioms chain
#print axioms accepts
end Latch
