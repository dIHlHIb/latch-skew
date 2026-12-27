import Stability
namespace Latch.Analysis

namespace System
variable (s : System)

theorem compare {x y : Curve} {h t : Nat} (fine : 128 ≤ s.M)
    (rx : ∀ j, j ≤ h → Rails s.U (x j)) (ry : ∀ j, j ≤ h → Rails s.U (y j))
    (blocks : Nat) (k : Int) (kp : 0 < k)
    (gx : s.Good x (2^blocks*k) h) (gy : s.Good y (2^blocks*k) h)
    (ht : t ≤ h) (count : t ≤ blocks*(s.M/64)) :
    s.Good x k h ∧ s.Good y k h ∧ ∀ i, near k (s.sum x t i) (s.sum y t i) s.budget := by
  induction blocks generalizing t k with
  | zero =>
    have e : t = 0 := by simp at count; exact count
    subst t
    have b := Int.le_of_lt (s.budgetPos fine)
    simp only [Int.pow_zero,Int.one_mul] at gx gy
    exact ⟨gx,gy,fun i => by simp [sum,near,b]⟩
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_assoc] at gx gy
    rw [Nat.succ_mul] at count
    let j := min t (n*(s.M/64))
    obtain ⟨a,b,l⟩ := ih (t := j) (2*k) (by omega) gx gy
      (by unfold j; omega) (by unfold j; omega)
    have p := Int.le_of_lt (s.budgetPos fine)
    have c : s.Good x k h := fun r hr i => half p (a r hr i)
    have d : s.Good y k h := fun r hr i => half p (b r hr i)
    refine ⟨c,d,?_⟩
    have g := s.extend fine kp rx ry c d l (n := t-j) (by unfold j; omega) (by unfold j; omega)
    rw [show j+(t-j)=t by unfold j; omega] at g
    exact g

theorem gronwall {x y : Curve} (H : Nat) (fine : 128 ≤ s.M)
    (rx : ∀ j, j ≤ H*s.M → Rails s.U (x j)) (ry : ∀ j, j ≤ H*s.M → Rails s.U (y j))
    (k : Int) (kp : 0 < k)
    (gx : s.Good x (2^(H*128)*k) (H*s.M)) (gy : s.Good y (2^(H*128)*k) (H*s.M))
    (t : Nat) (ht : t ≤ H*s.M) (i : Bool) :
    near k (x t i) (y t i) (3*s.U) := by
  have a := Nat.mul_le_mul_left H (show s.M ≤ 128*(s.M/64) by omega)
  rw [← Nat.mul_assoc] at a
  obtain ⟨b,c,d⟩ := s.compare fine rx ry (H*128) k kp gx gy ht (Nat.le_trans ht a)
  exact s.states fine b c ht d i
end System

-- The integral equation on bounded intervals. The trajectory is supplied
-- independently, with no local step inequality or rounding rule.
def Solution (s : Nat → System) (x : Nat → Curve) :=
  (∀ n t, Rails (s n).U (x n t)) ∧ ∀ (H : Nat) (k : Int), 0 < k →
    ∃ N, ∀ n, N ≤ n → (s n).Good (x n) k (H*(s n).M)

variable {s : Nat → System} {x y : Nat → Curve}

theorem unique (fine : ∀ n, n ≤ (s n).M) (a : Solution s x) (b : Solution s y)
    (H : Nat) (k : Int) (hk : 0 < k) :
    ∃ N, ∀ n, N ≤ n → ∀ t, t ≤ H*(s n).M → ∀ i,
      near k (x n t i) (y n t i) (s n).U := by
  have pos : 0 < 2^(H*128)*(3*k) := Int.mul_pos (Int.pow_pos (by decide)) (by omega)
  obtain ⟨L,h⟩ := a.2 H _ pos
  obtain ⟨R,g⟩ := b.2 H _ pos
  refine ⟨L+R+128,?_⟩
  intro n hn t ht i
  have z := (s n).gronwall H (by have := fine n; omega)
    (fun j _ => a.1 n j) (fun j _ => b.1 n j) (3*k) (by omega)
    (h n (by omega)) (g n (by omega)) t ht i
  simp only [near,Int.mul_assoc] at z ⊢
  omega

-- Order tests against a rational threshold, allowing arbitrarily small
-- normalized error. The sample index may depend on the resolution.
def Read (s : Nat → System) (x : Nat → Curve) (t : Nat → Nat) (upper : Bool) :=
  ∀ k : Int, 0 < k → ∃ N, ∀ n, N ≤ n → ∀ i,
    if upper then k*(5*x n (t n) i-(s n).U) ≤ (s n).U
    else k*(4*(s n).U-5*x n (t n) i) ≤ (s n).U

theorem transfer (fine : ∀ n, n ≤ (s n).M) (a : Solution s x) (b : Solution s y)
    (H : Nat) (t : Nat → Nat) (ht : ∀ n, t n ≤ H*(s n).M) (upper : Bool)
    (ok : ∀ n i, if upper then 5*x n (t n) i ≤ (s n).U else 4*(s n).U ≤ 5*x n (t n) i) :
    Read s y t upper := by
  intro k hk
  obtain ⟨N,e⟩ := unique fine a b H (5*k) (by omega)
  refine ⟨N,?_⟩
  intro n hn i
  have d := e n hn _ (ht n) i
  have z := ok n i
  cases upper <;> simp only [Bool.false_eq_true,↓reduceIte] at z ⊢
  all_goals
    have g := Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt hk)
    simp only [near,Int.mul_sub,Int.mul_assoc 5 k,Int.mul_left_comm k 4,Int.mul_left_comm k 5] at d g ⊢
    omega

#print axioms System.gronwall
#print axioms unique
#print axioms transfer
end Latch.Analysis
