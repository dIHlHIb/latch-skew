import Central
import FixedReads
namespace Latch
open Analysis

def alignedInput (θ : Four) (n : Nat) :=
  central (n+1) (Nat.succ_pos _) (full _ θ)
def alignedSystem (θ : Four) (n : Nat) := Analysis.model (alignedInput θ n)

-- y−x ≥ 36.580159 mV, in the same normalized order convention as Read.
def Lead (x : Nat → Analysis.Curve) :=
  ∀ k : Int, 0 < k → ∃ N, ∀ n, N ≤ n →
    let q := centreGrid (n+1) (Nat.succ_pos _)
    let y := x n (35840*(n+1))
    k*(q.B*3658015900 + y false + y true - q.U) ≤ q.U

theorem aligned28 (θ : Four) :
    (∃ x, Solution (alignedSystem θ) x) ∧ ∀ x, Solution (alignedSystem θ) x → Lead x := by
  have f (n : Nat) : n ≤ (alignedSystem θ n).M := by
    change n ≤ 1280*(n+1)
    omega
  have a : Solution (alignedSystem θ) (fun n => (alignedInput θ n).solution) :=
    solves (alignedInput θ) (fun _ => rfl) f
  refine ⟨⟨_,a⟩,?_⟩
  intro x b k hk
  obtain ⟨N,h⟩ := Analysis.unique f a b 28 (2*k) (by omega)
  refine ⟨N,?_⟩
  intro n hn
  let q := centreGrid (n+1) (Nat.succ_pos _)
  let t := 35840*(n+1)
  have z : q.B*3658015900 ≤ q.U -
      (alignedInput θ n).solution t false - (alignedInput θ n).solution t true :=
    lead413 _ _ (full _ θ)
  have w := Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt hk)
  have e (i : Bool) : near (2*k) ((alignedInput θ n).solution t i) (x n t i) q.U :=
    h n hn t (by unfold t; change 35840*(n+1) ≤ 28*(1280*(n+1)); omega) i
  have l := e false
  have r := e true
  change k*(q.B*3658015900 + x n t false + x n t true-q.U) ≤ q.U
  simp only [near,Int.mul_sub,Int.mul_add,Int.mul_assoc 2 k] at w l r ⊢
  omega

theorem centralExample :
    (∃ x, Solution (alignedSystem adverseFour) x ∧ Lead x) ∧
    Decision (boxSystem adverseFour midSix) false := by
  obtain ⟨⟨x,h⟩,z⟩ := aligned28 adverseFour
  exact ⟨⟨x,h,z x h⟩,interior _ _⟩

#print axioms aligned28
#print axioms centralExample
end Latch
