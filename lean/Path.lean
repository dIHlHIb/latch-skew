import Budget
import PhysicalLoss
namespace Energy

-- F steps per fs, C is the common denominator for link sizes in aF.
-- G controls voltage precision. Each strip has width w in integer units.
structure Units where
  F : Nat
  C : Int
  G : Int
  fine : 4000 ≤ F
  cp : 0 < C
  gp : 0 < G

namespace Units
def w (q : Units) := 240000000*N*(q.F:Int)*q.C*q.G
def skipWidth (q : Units) := (slow+fast)*q.C*q.G
def cap (q : Units) := 120*N*N*(3*401*q.C)*(1000*q.F)
def stop (q : Units) := 44000*q.F

variable (q : Units)

theorem wp : 0 < q.w := by
  have h := q.fine
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) q.cp) q.gp

theorem sp : 0 < q.skipWidth := Int.mul_pos (Int.mul_pos (by decide) q.cp) q.gp

theorem price : H*(42*q.cap+100*q.cap)*q.G < 100*audit.area*(q.w-q.skipWidth) := by
  rw [strips]
  have z := Int.mul_le_mul_of_nonneg_right
    (show (4000:Int) ≤ q.F by have := q.fine; omega) (Int.le_of_lt q.cp)
  have z' := Int.mul_le_mul_of_nonneg_right z (Int.le_of_lt q.gp)
  have := Int.mul_pos q.cp q.gp
  simp only [H,cap,w,skipWidth,fast,slow,N,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc] at z' ⊢
  rw [show q.C*(1000*((q.F:Int)*q.G))=1000*((q.F:Int)*(q.C*q.G)) by ac_rfl]
  omega

end Units

-- Cumulative injections A and B in rate units. They increase by u,v
-- measured in 240000*N^2*C times V/ps at each fine tick.
structure Path (q : Units) where
  s : Nat → Int
  A : Nat → Int
  B : Nat → Int
  start : s 0 = 0
  nonneg : ∀ t, 0 ≤ s t
  rise : ∀ t, 0 ≤ A t ∧ A t ≤ q.cap
  fall : ∀ t, 0 ≤ B t ∧ B t ≤ q.cap
  u : ∀ t, 0 ≤ A (t+1)-A t ∧ A (t+1)-A t ≤ slow*q.C
  v : ∀ t, 0 ≤ B (t+1)-B t ∧ B (t+1)-B t ≤ fast*q.C
  off : ∀ t, q.stop ≤ t → A (t+1) = A t ∧ B (t+1) = B t
  law : ∀ (t j : Nat), j < 9360 → (j:Int)*q.w ≤ s t → s t ≤ ((j:Int)+1)*q.w →
    s (t+1)-s t ≤ (A (t+1)-A t + (B (t+1)-B t) - 1200*D j*q.C)*q.G

variable {q : Units}

theorem locate (x : Path q) (t : Nat) (hi : x.s t < 9360*q.w) :
    ∃ j : Nat, j < 9360 ∧ (j:Int)*q.w ≤ x.s t ∧ x.s t ≤ ((j:Int)+1)*q.w := by
  let j := (x.s t/q.w).toNat
  have l := Int.ediv_nonneg (x.nonneg t) (Int.le_of_lt q.wp)
  have e : (j:Int) = x.s t/q.w := Int.toNat_of_nonneg l
  have m := (Int.ediv_lt_iff_lt_mul q.wp).mpr hi
  refine ⟨j,by omega,?_⟩
  rw [e,Int.add_mul,Int.one_mul,Int.mul_comm _ q.w]
  have := Int.emod_add_ediv (x.s t) q.w
  have := Int.emod_nonneg (x.s t) (Int.ne_of_gt q.wp)
  have := Int.emod_lt_of_pos (x.s t) q.wp
  omega

theorem overshoot (x : Path q) (t : Nat) (hi : x.s t < 9360*q.w) :
    x.s (t+1)-x.s t ≤ q.skipWidth := by
  obtain ⟨j,h,l,r⟩ := locate x t hi
  have g := x.law t j h l r
  apply Int.le_trans g
  apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt q.gp)
  have := (x.u t).2
  have := (x.v t).2
  have := Int.mul_nonneg (valid j h).loss (Int.le_of_lt q.cp)
  rw [Int.add_mul,Int.mul_assoc]
  omega

def spent (x : Path q) (t : Nat) := H*(42*x.A t+100*x.B t)*q.G

theorem more (x : Path q) (t : Nat) : spent x t ≤ spent x (t+1) := by
  have := (x.u t).1
  have := (x.v t).1
  unfold spent
  apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt q.gp)
  apply Int.mul_le_mul_of_nonneg_left _ (by decide)
  omega

theorem costStep (x : Path q) (t j : Nat) (hj : j < 9360)
    (l : (j:Int)*q.w ≤ x.s t) (r : x.s t ≤ ((j:Int)+1)*q.w) :
    100*M j*(x.s (t+1)-x.s t) ≤ spent x (t+1)-spent x t := by
  have p := (valid j hj).positive
  have z := Int.mul_le_mul_of_nonneg_left (x.law t j hj l r) (show 0 ≤ 100*M j by omega)
  rw [← Int.mul_assoc (100*M j)] at z
  have g := rates j hj (Int.le_of_lt q.cp) (x.u t).1 (x.u t).2 (x.v t).1 (x.v t).2
  apply Int.le_trans z
  unfold spent
  rw [← Int.sub_mul,← Int.mul_sub,
    show 42*x.A (t+1)+100*x.B (t+1)-(42*x.A t+100*x.B t) =
      42*(x.A (t+1)-x.A t)+100*(x.B (t+1)-x.B t) by omega]
  exact Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt q.gp)

#print axioms Units.price
#print axioms overshoot
#print axioms costStep
end Energy
