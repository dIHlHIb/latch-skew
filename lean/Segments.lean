import FaceCore
namespace Latch

theorem append {p : Setup} {n k m : Nat} {x y z : Pair}
    (h : replay p n k x = some y) (g : replay p m (k+n) y = some z) :
    replay p (n+m) k x = some z := by
  induction n generalizing k x with
  | zero => simp [replay] at h; subst y; simpa using g
  | succ n ih =>
    rw [replay] at h
    rw [Nat.succ_add,replay]
    split at h
    · rename_i a
      rw [if_pos a]
      rw [show k+(n+1)=k+1+n by omega] at g
      exact ih h g
    · contradiction

private theorem idle (p : Setup) (a n k : Nat) (x : Pair)
    (h : ∀ j, j < a → p.forcing j = p.forcing 0)
    (ok : replay p 1 0 x = some x) (lim : k+n ≤ a) : replay p n k x = some x := by
  have one : ∀ j, j < a → replay p 1 j x = some x := by
    intro j hj
    have eq : ∀ u v i, rhs p j u v i = rhs p 0 u v i := by
      intro u v i; unfold rhs; rw [h j hj]
    have repairEq : ∀ r v, repair p j x r v = repair p 0 x r v := by
      intro r
      induction r with
      | zero => intro v; rfl
      | succ r ih =>
        intro v
        rw [repair,repair]
        simp only [change,eq,ih]
    simpa only [replay,repairEq,step,slack,eq] using ok
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm n 1]
    exact append (one k (by omega)) (ih (k+1) (by omega))

theorem quietJitter : replay jitter 5112 0 (0,0) = some (0,0) := by
  apply idle _ 5112
  · intro j hj
    simp [jitter,active,show ¬16*320-8 ≤ j by omega,show ¬19*320-8 ≤ j by omega]
  · decide +kernel
  · decide

theorem quietOrder :
    replay (aligned 1280 true 413) 15564 4916 (3687,4916) = some (3687,4916) := by
  apply idle _ 20480
  · intro j hj
    simp [aligned,active,show ¬16*1280 ≤ j by omega,show ¬19*1280 ≤ j by omega]
  · decide +kernel
  · decide

#print axioms append
#print axioms quietJitter
#print axioms quietOrder
end Latch
