import RealTime
import Speed
namespace Latch.Analysis

variable {s : Nat → System} {u : Nat → Nat} {x : Nat → Curve}

-- A continuous curve is represented by a uniformly Cauchy sequence of
-- grids. The integral is specified by left sums to every positive accuracy.
def ContinuousSolution (s : Nat → System) (u : Nat → Nat) (x : Nat → Curve) :=
  (∀ n, n ≤ u n) ∧ Uniform (s ∘ u) x ∧ Solution (s ∘ u) x

theorem restrict (h : Solution s x) (w : ∀ n, n ≤ u n) : Solution (s ∘ u) (x ∘ u) := by
  refine ⟨fun n t => h.1 (u n) t,?_⟩
  intro H k p
  obtain ⟨N,z⟩ := h.2 H k p
  exact ⟨N,fun n hn => z _ (Nat.le_trans hn (w n))⟩

theorem existsContinuous (f : ∀ n, n ≤ (s n).M) (h : Solution s x) (b : ∀ n, Slow (s n) (x n)) :
    ∃ u y, ContinuousSolution s u y := by
  obtain ⟨u,w,e⟩ := extract f h b
  exact ⟨u,x ∘ u,w,e,restrict h w⟩

-- All times from the 100 ps read onward, independently of which fine
-- grids are used for a continuous representative.
def Verdict (s : Nat → System) (upper : Bool) :=
  (∃ u y, ContinuousSolution s u y) ∧
  ∀ u y, ContinuousSolution s u y →
    Read (s ∘ u) y (fun n => 100*(s (u n)).M) upper ∧
    ∀ H r, Read (s ∘ u) y
      (fun n => 100*(s (u n)).M+atTime H r (s (u n)).M) upper

theorem anytime {d : Nat} {upper : Bool} (f : ∀ n, n ≤ (s n).M)
    (z : Stays s d upper) (h : ContinuousSolution s u x)
    (H : Nat) (t : Nat → Nat) (l : ∀ n, d*(s (u n)).M ≤ 1000*t n)
    (a : ∀ n, t n ≤ H*(s (u n)).M) : Read (s ∘ u) x t upper := by
  obtain ⟨y,b⟩ := z.1
  have g (n : Nat) : n ≤ ((s ∘ u) n).M := Nat.le_trans (h.1 n) (f _)
  intro k hk
  obtain ⟨A,e⟩ := z.2 y b H (2*k) (by omega)
  obtain ⟨B,r⟩ := unique g (restrict b h.1) h.2.2 H (10*k) (by omega)
  refine ⟨A+B,?_⟩
  intro n hn i
  have w := e (u n) (by have := h.1 n; omega) _ (l n) (a n) i
  have q := r n (by omega) _ (a n) i
  cases upper <;> simp only [Bool.false_eq_true,↓reduceIte,Function.comp_apply,
    near,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm k 4,Int.mul_left_comm k 5] at w q ⊢ <;> omega

theorem conclude {d : Nat} {upper : Bool} (f : ∀ n, n ≤ (s n).M)
    (h : Solution s x) (b : ∀ n, Slow (s n) (x n)) (z : Stays s d upper)
    (hd : d ≤ 100000) : Verdict s upper := by
  refine ⟨existsContinuous f h b,?_⟩
  intro u y c
  have l (n : Nat) : d*(s (u n)).M ≤ 1000*(100*(s (u n)).M) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hd
  refine ⟨anytime f z c 100 _ l (fun _ => Nat.le_refl _),?_⟩
  intro H r
  apply anytime f z c (100+H)
  · intro n; have := l n; omega
  intro n
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (r.bound _) _

#print axioms existsContinuous
#print axioms anytime
#print axioms conclude
end Latch.Analysis
