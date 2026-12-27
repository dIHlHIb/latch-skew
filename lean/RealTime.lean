import Extraction
namespace Latch.Analysis

-- H·r ps with r in [0,1]. This includes each nonnegative time for some H.
def atTime (H : Nat) (r : Fraction) (M : Nat) := r.digit (H*M)

theorem timeCell {H k : Nat} (h : 0 < H) (p : 0 < k) (r : Fraction)
    (M : Nat) (g : 96*k ≤ M) :
    cell M k (r.digit (H*(96*k))-1) (atTime H r M) := by
  let K := 96*k
  have kp : 0 < K := by unfold K; omega
  have mp : 0 < M := by omega
  let a := r.digit (H*K)
  let t := r.digit (H*M)
  have l : a*M ≤ (t+1)*K := by
    apply Nat.le_of_mul_le_mul_left _ h
    rw [Nat.mul_left_comm,Nat.mul_left_comm H (t+1)]
    exact r.coherent _ _ (Nat.mul_pos h kp) (Nat.mul_pos h mp)
  have u : t*K ≤ (a+1)*M := by
    apply Nat.le_of_mul_le_mul_left _ h
    rw [Nat.mul_left_comm,Nat.mul_left_comm H (a+1)]
    exact r.coherent _ _ (Nat.mul_pos h mp) (Nat.mul_pos h kp)
  change (a-1)*M/K ≤ t ∧ t ≤ (a-1+2)*M/K
  refine ⟨?_,(Nat.le_div_iff_mul_le kp).mpr (Nat.le_trans u (Nat.mul_le_mul_right M (by omega)))⟩
  apply Nat.le_of_mul_le_mul_right _ kp
  apply Nat.le_trans (Nat.div_mul_le_self _ _)
  rw [Nat.sub_mul,Nat.one_mul]
  rw [Nat.add_mul,Nat.one_mul] at l
  change K ≤ M at g
  omega

-- Cauchy evaluation at each real time, with the same N for all times
-- in the bounded interval.
theorem evaluations {s : Nat → System} {x : Nat → Curve}
    (f : ∀ n, n ≤ (s n).M) (e : Uniform s x) (H k : Nat) (h : 0 < H) (p : 0 < k) :
    ∃ N, ∀ n m, N ≤ n → N ≤ m → ∀ r : Fraction, ∀ i,
      near k ((s m).U*x n (atTime H r (s n).M) i)
        ((s n).U*x m (atTime H r (s m).M) i) ((s n).U*(s m).U) := by
  obtain ⟨N,z⟩ := e H k p
  refine ⟨N+96*k,?_⟩
  intro n m hn hm r
  exact z n m (by omega) (by omega) _ (Nat.le_trans (Nat.sub_le _ _) (r.bound _)) _ _
    (timeCell h p r _ (by have := f n; omega)) (timeCell h p r _ (by have := f m; omega))

theorem integerTime (H M : Nat) : atTime H Fraction.one M = H*M := by
  simp [atTime,Fraction.one,Fraction.rational]

#print axioms timeCell
#print axioms evaluations
#print axioms integerTime
end Latch.Analysis
