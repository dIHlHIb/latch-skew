import Slab
namespace Latch

variable {p : Setup} {q : Grid p}

theorem afterJoin (x : Motion q) {k : Nat} {v : Pair} (b : x.bound k v) :
    x.bound k (join v) := by
  intro i
  have a := b i
  have d := x.valid (k*q.T) i
  have e : coord (join v) i = max 0 (coord v i) := by cases i <;> rfl
  rw [e]
  by_cases h : 0 ≤ coord v i
  · rw [Int.max_eq_right h]; exact a
  have := Int.mul_le_mul_of_nonneg_left (show coord v i ≤ 0 by omega) (Int.le_of_lt q.bp)
  rw [Int.max_eq_left (by omega),Int.mul_zero]
  rw [Int.mul_zero] at this
  cases u : p.upper <;> simp [sense,u] at a ⊢ <;> omega

theorem track (x : Motion q) {k n : Nat} {u v : Pair}
    (b : x.bound k u) (ok : replay p n k u = some v) : x.bound (k+n) v := by
  induction n generalizing k u with
  | zero => simp [replay] at ok; subst v; exact b
  | succ n ih =>
    rw [replay] at ok
    split at ok
    · rename_i h
      rw [show k+(n+1)=k+1+n by omega]
      exact ih (afterJoin x (slab x h b)) ok
    · contradiction

theorem reach (x : Motion q) {n : Nat} {test : Pair → Bool}
    (ok : check p n test = true) : ∃ v, x.bound n v ∧ test v = true := by
  have b : x.bound 0 (0,0) := by
    intro i
    cases i <;> simp [x.initial,coord,sense]
  unfold check at ok
  split at ok
  · rename_i v h
    exact ⟨v,by simpa using track x b h,ok⟩
  · contradiction

theorem trap (x : Motion q) {j : Nat} {u : Pair}
    (start : x.bound j u) (constant : ∀ k, j ≤ k → step p k u u = true)
    (k : Nat) (hk : j ≤ k) : x.bound k u := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero => exact start
  | succ r ih =>
    rw [← Nat.add_assoc]
    exact slab x (constant (j+r) (by omega)) ih

#print axioms track
#print axioms reach
#print axioms trap
end Latch
