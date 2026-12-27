import Benchmark
namespace Latch
open Analysis

-- Deadline in fs, horizon in ps. A single resolution suffices for the
-- whole interval, including choices of the read time varying with n.
def Stays (s : Nat → Analysis.System) (deadline : Nat) (upper : Bool) :=
  (∃ x, Solution s x) ∧ ∀ y, Solution s y → ∀ (H : Nat) (k : Int), 0 < k →
    ∃ N, ∀ n, N ≤ n → ∀ t, deadline*(s n).M ≤ 1000*t → t ≤ H*(s n).M → ∀ i,
      if upper then k*(5*y n t i-(s n).U) ≤ (s n).U
      else k*(4*(s n).U-5*y n t i) ≤ (s n).U

theorem stays {s : Nat → Analysis.System} {x : Nat → Curve} {deadline : Nat} {upper : Bool}
    (f : ∀ n, n ≤ (s n).M) (h : Solution s x)
    (a : ∀ n t, deadline*(s n).M ≤ 1000*t → ∀ i,
      if upper then 5*x n t i ≤ (s n).U else 4*(s n).U ≤ 5*x n t i) :
    Stays s deadline upper := by
  refine ⟨⟨_,h⟩,?_⟩
  intro y b H k hk
  obtain ⟨N,e⟩ := Analysis.unique f h b H (5*k) (by omega)
  refine ⟨N,?_⟩
  intro n hn t l u i
  have d := e n hn t u i
  have z := a n t l i
  cases upper <;> simp only [Bool.false_eq_true,↓reduceIte] at z ⊢
  all_goals
    have g := Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt hk)
    simp only [near,Int.mul_sub,Int.mul_assoc 5 k,Int.mul_left_comm k 4,Int.mul_left_comm k 5] at d g ⊢
    omega

theorem stayCorner (m : Nat) (hm : m < 64) (θ : Four) : Stays (cornerSystem m θ) 44000 true := by
  let r := familyVertex m (fun j => full (gridV m j) θ)
  have f (n : Nat) : n ≤ (cornerSystem m θ n).M := by change n ≤ 5*(n+1); omega
  apply stays f (solves r (fun _ => rfl) f)
  intro n t ht i
  let q := gridV m n
  have w : q.W ≤ q.B*q.B := by rw [precision q rfl]; exact Int.le_refl _
  change 44000*(5*(n+1)) ≤ 1000*t at ht
  exact holdAt m hm ((r n).compensated w) t (by change 220*(n+1) ≤ t; omega) i

theorem stayInterior (θ : Four) (r : Six) : Stays (boxSystem θ r) 86025 false := by
  let u := familyBox (fun j => narrow (gridJ j) θ)
    (fun j => r.offsets (16*(j+1))) (fun _ => r.within _)
  have f (n : Nat) : n ≤ (boxSystem θ r n).M := by change n ≤ 320*(n+1); omega
  apply stays f (solves u (fun _ => rfl) f)
  intro n t ht i
  let q := gridJ n
  have w : q.W ≤ q.B*q.B := by rw [precision q rfl]; exact Int.le_refl _
  change 86025*(320*(n+1)) ≤ 1000*t at ht
  exact flipAt ((u n).compensated w) t (by change 27528*(n+1) ≤ t; omega) i

theorem stayCapped (θ : Four) (c r : Six) : Stays (cappedSystem θ c r) 88651 true := by
  let u := fun n => sources401 (mesh401 n) θ c r
  have f (n : Nat) : n ≤ (cappedSystem θ c r n).M := by change n ≤ 1000*(4000+n); omega
  apply stays f (Energy.solves401 (g := mesh401) u (by intro n; change (n:Int) ≤ (n:Int)+1; omega))
  intro n t ht i
  change 88651*(1000*(mesh401 n).F) ≤ 1000*t at ht
  exact ((u n).holds t (by omega) i).2

theorem staySample (n : Nat) (h : Draws.Safe (timing n)) (θ : Four) :
    Stays (sampleSystem n θ) 88651 true := by
  let u := fun j => Draws.circuit (timing n) (validTiming n) (threshold (Energy.refineGrid j) θ)
  have f (j : Nat) : j ≤ (sampleSystem n θ j).M := by change j ≤ 1000*(4000+j); omega
  apply stays f (Draws.solves (g := Energy.refineGrid) u (by intro j; change (j:Int) ≤ (j:Int)+1; omega))
  intro j t ht i
  change 88651*(1000*(Energy.refineGrid j).F) ≤ 1000*t at ht
  exact Draws.safeRead _ (validTiming n) (threshold (Energy.refineGrid j) θ) rfl h t (by omega) i

#print axioms stays
#print axioms stayCorner
#print axioms stayInterior
#print axioms stayCapped
#print axioms staySample
end Latch
