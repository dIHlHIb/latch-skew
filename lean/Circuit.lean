import Cooling
namespace Energy
open Latch

namespace Units
def U (q : Units) := N*q.w
def W (q : Units) := 240000000*q.U*q.F
variable (q : Units)

theorem up : 0 < q.U := Int.mul_pos (by decide) q.wp

theorem fineW : 705600*q.U ≤ q.W := by
  have f : (1:Int) ≤ q.F := by have := q.fine; omega
  have m := Int.mul_le_mul_of_nonneg_left f (Int.le_of_lt q.up)
  have := q.up
  unfold W; rw [Int.mul_assoc]
  omega

theorem positive : 0 < q.W := by have := q.up; have := q.fineW; omega

theorem scale : q.W*(q.C*q.G) = q.w*q.w := by
  change 240000000*(N*q.w)*q.F*(q.C*q.G) = _
  conv => rhs; lhs; unfold w
  ac_rfl

theorem smallCap : q.cap*q.G ≤ q.U := by
  have m := Int.mul_nonneg (show (0:Int) ≤ q.F by omega)
    (Int.le_of_lt (Int.mul_pos q.cp q.gp))
  simp only [cap,U,w,N,Int.mul_assoc]
  rw [show q.C*(1000*((q.F:Int)*q.G)) = 1000*((q.F:Int)*(q.C*q.G)) by ac_rfl]
  omega

end Units

structure Circuit (q : Units) where
  a : Bool → Int
  b : Bool → Int
  A : Nat → Bool → Int
  start : ∀ i, A 0 i = 0
  drive : ∀ i, 3200*q.w ≤ a i ∧ a i ≤ 3800*q.w
  restore : ∀ i, 3200*q.w ≤ b i ∧ b i ≤ 3800*q.w
  total : ∀ t i, 0 ≤ A t i ∧ A t i*q.G ≤ q.U
  rate : ∀ t i, 0 ≤ A (t+1) i - A t i
  quiet : ∀ t, q.stop ≤ t → ∀ i, A (t+1) i = A t i

namespace Circuit
variable {q : Units} (c : Circuit q)

def current (i : Bool) (x : Bool → Int) :=
  1200*field i q.U (c.a i) (c.b i) (x i) (x (!i))

def flow : Nat → Bool → Int
  | 0, _ => 0
  | t+1, i => (q.W*flow t i + c.current i (flow t)) / q.W +
      (c.A (t+1) i-c.A t i)*q.G

theorem range (t : Nat) (i : Bool) :
    0 ≤ c.flow t i ∧ c.flow t i ≤ q.U+c.A t i*q.G ∧ c.flow t i ≤ 2*q.U := by
  have ht (n : Nat) : 0 ≤ c.A n i*q.G ∧ c.A n i*q.G ≤ q.U :=
    ⟨Int.mul_nonneg (c.total n i).1 (Int.le_of_lt q.gp),
      (c.total n i).2⟩
  have p := q.up
  induction t generalizing i with
  | zero => rw [flow,c.start,Int.zero_mul]; omega
  | succ t ih =>
    have x := ih i (by intro n; exact ht n)
    have y := ih (!i) (by
      intro n
      exact ⟨Int.mul_nonneg (c.total n _).1 (Int.le_of_lt q.gp),
        (c.total n _).2⟩)
    have hp := q.wp
    have a := (c.drive i).1
    have b := (c.restore i).1
    have z := ht t
    have z' := ht (t+1)
    have lo := updatedMono i (show 0 ≤ c.a i by omega) (show 0 ≤ c.b i by omega)
      y.1 y.2.2 (Int.le_refl _) x.1 x.2.2 q.fineW
    have hi := updatedMono i (show 0 ≤ c.a i by omega) (show 0 ≤ c.b i by omega)
      y.1 y.2.2 x.1 x.2.1 (by omega) q.fineW
    have e := rails i (c.a i) (c.b i) (c.flow t (!i)) (Int.le_of_lt p)
    have f := ownMono i q.U (c.a i) (c.b i) (c.flow t (!i))
      (show q.U ≤ q.U+c.A t i*q.G by omega)
    rw [Int.mul_zero] at lo
    let u := q.W*c.flow t i + c.current i (c.flow t)
    have l : 0 ≤ u := by unfold u current; omega
    have h : u ≤ q.W*(q.U+c.A t i*q.G) := by unfold u current; omega
    have lower := Int.ediv_nonneg l (Int.le_of_lt q.positive)
    have upper : u/q.W ≤ q.U+c.A t i*q.G := by
      apply Int.le_of_mul_le_mul_left _ q.positive
      have := Int.emod_add_ediv u q.W
      have := Int.emod_nonneg u (Int.ne_of_gt q.positive)
      omega
    have g := Int.mul_nonneg (c.rate t i) (Int.le_of_lt q.gp)
    rw [flow,Int.sub_mul]
    rw [Int.sub_mul] at g
    unfold u at lower upper
    omega

theorem truncation (t : Nat) (i : Bool) :
    q.W*(c.flow (t+1) i-c.flow t i-(c.A (t+1) i-c.A t i)*q.G) ≤ c.current i (c.flow t) := by
  let y := q.W*c.flow t i + c.current i (c.flow t)
  have e := Int.emod_add_ediv y q.W
  have h := Int.emod_nonneg y (Int.ne_of_gt q.positive)
  unfold y at e h
  rw [flow,Int.mul_sub,Int.mul_sub,Int.mul_add]
  omega

#print axioms range
#print axioms truncation
end Circuit
end Energy
