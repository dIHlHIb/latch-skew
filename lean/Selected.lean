import Finishes
import Equation401
namespace Draws
open Latch Latch.Analysis Energy
variable {q : Units}

def model (c : Circuit q) : Latch.Analysis.System where
  U := q.U
  M := 1000*q.F
  a := c.a
  b := c.b
  A := fun t i => c.A t i*q.G
  up := q.up
  ap := by intro i; have := (c.drive i).1; have := q.wp; omega
  bp := by intro i; have := (c.restore i).1; have := q.wp; omega

theorem modelW (c : Circuit q) : (model c).W = q.W := by
  change 240000*q.U*((1000*q.F:Nat):Int) = 240000000*q.U*q.F
  rw [Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm q.U]
  change 240000*(1000*(q.U*q.F)) = _
  rw [← Int.mul_assoc 240000,Int.mul_assoc 240000000]
  rfl

theorem solves {g : Nat → Units} (c : ∀ n, Circuit (g n))
    (prec : ∀ n : Nat, (n:Int) ≤ (g n).G) :
    Solution (fun n => model (c n)) (fun n => (c n).flow) := by
  constructor
  · intro n t i
    have z := (c n).range t i
    exact ⟨z.1,z.2.2⟩
  intro h k p
  refine ⟨k.toNat*(h*1000),?_⟩
  intro n hn t ht i
  change t ≤ h*(1000*(g n).F) at ht
  rw [← Nat.mul_assoc] at ht
  have e := (c n).sumError t i
  have f : k*t ≤ (g n).U := by
    have z := Nat.mul_le_mul_left k.toNat ht
    rw [← Nat.mul_assoc] at z
    have a := Int.ofNat_le.mpr (Nat.le_trans z (Nat.mul_le_mul_right _ hn))
    rw [Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg (Int.le_of_lt p)] at a
    apply Int.le_trans _ (enough (g n))
    rw [Int.mul_comm ((g n).F:Int)]
    exact Int.le_trans a (Int.mul_le_mul_of_nonneg_right (prec n) (by omega))
  have b := Int.mul_le_mul_of_nonneg_left e.2 (Int.le_of_lt p)
  rw [← Int.mul_assoc] at b
  have z := Int.le_trans b (Int.mul_le_mul_of_nonneg_right f (Int.le_of_lt (g n).positive))
  have a := Int.mul_nonneg (Int.le_of_lt p) e.1
  rw [Int.mul_comm (g n).U] at z
  unfold Latch.Analysis.System.budget
  rw [modelW]
  change near k ((c n).currentSum t i)
    ((g n).W*((c n).flow t i-(c n).A t i*(g n).G)) ((g n).W*(g n).U)
  exact ⟨z,by unfold Circuit.error at a z; rw [← Int.neg_sub,Int.mul_neg]; omega⟩

def Run (s : Starts) (b : Bounded s) (θ : ∀ n, Threshold (refineGrid n)) :=
  fun n => model (circuit s b (θ n))

def Retains (s : Starts) :=
  ∃ b : Bounded s, ∀ θ, (∃ x, Solution (Run s b θ) x) ∧
    ∀ y, Solution (Run s b θ) y →
      Read (Run s b θ) y (fun n => 100000*(refineGrid n).F) true

theorem retains (s : Starts) (b : Bounded s) (h : Safe s) : Retains s := by
  refine ⟨b,?_⟩
  intro θ
  let c := fun n => circuit s b (θ n)
  have a := solves (g := refineGrid) c (by intro n; change (n:Int) ≤ (n:Int)+1; omega)
  have f (n : Nat) : n ≤ (model (c n)).M := by change n ≤ 1000*(4000+n); omega
  refine ⟨⟨_,a⟩,?_⟩
  intro y g
  apply transfer f a g 100 _ (by
    intro n
    change 100000*(refineGrid n).F ≤ 100*(1000*(refineGrid n).F)
    omega)
  intro n i
  exact safeRead s b (θ n) rfl h _ (by omega) i

#print axioms solves
#print axioms retains
end Draws
