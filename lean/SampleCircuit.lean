import Activation
import WholeBox
namespace Draws
open Latch Energy

structure Threshold (q : Units) where
  a : Bool → Int
  b : Bool → Int
  boost : ∀ i, 3200*q.w ≤ a i ∧ a i ≤ 3800*q.w
  restore : ∀ i, 3200*q.w ≤ b i ∧ b i ≤ 3800*q.w

variable {q : Units}

theorem ended (s : Starts) (b : Bounded s) (t : Nat) (h : q.stop ≤ t) (i : Bool) :
    charge s q.F (t+1) i = charge s q.F t i := by
  let L := duration i*q.F
  let a := times q.F s i
  have w : insideWindow q.F i a := timeOK q.F b i
  have e : a.x+L ≤ t ∧ a.y+L ≤ t ∧ a.z+L ≤ t := by
    unfold Units.stop at h
    unfold L
    cases i <;> simp [insideWindow,window,duration] at w ⊢ <;> omega
  have z (u : Nat) (hu : u+L ≤ t) : ramp u L (t+1) = ramp u L t := by unfold ramp; omega
  unfold charge Triple.sum
  rw [z _ e.1,z _ e.2.1,z _ e.2.2]

theorem capacity (s : Starts) (t : Nat) (i : Bool) :
    0 ≤ charge s q.F t i ∧ charge s q.F t i*q.G ≤ q.U ∧
      0 ≤ charge s q.F (t+1) i-charge s q.F t i := by
  let a := times q.F s i
  let L := duration i*q.F
  have l : 0 ≤ a.sum L t := by
    have := (rampBounds a.x L t).1
    have := (rampBounds a.y L t).1
    have := (rampBounds a.z L t).1
    unfold Triple.sum; omega
  have z := a.bounds L t
  have m : 0 ≤ factor i*413 := by cases i <;> decide
  unfold charge
  refine ⟨Int.mul_nonneg m l,?_,?_⟩
  · have h : factor i*413*(3*(L:Int)) ≤ N*(240000000*N*(q.F:Int)) := by
      unfold L
      cases i <;> simp [duration,factor,N,Int.mul_assoc] <;> omega
    have e := Int.mul_le_mul_of_nonneg_right (Int.le_trans
      (Int.mul_le_mul_of_nonneg_left z.2.1 m) h) (Int.le_of_lt q.gp)
    apply Int.le_trans e
    have p := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q.C by have := q.cp; omega)
      (Int.mul_nonneg (show 0 ≤ 240000000*N by decide) (show 0 ≤ (q.F:Int) by omega))
    rw [Int.mul_one] at p
    unfold Units.U Units.w
    rw [Int.mul_assoc N]
    exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right p (Int.le_of_lt q.gp)) (by decide)
  · exact Int.sub_nonneg_of_le (Int.mul_le_mul_of_nonneg_left z.2.2 m)

def circuit (s : Starts) (h : Bounded s) (θ : Threshold q) : Circuit q where
  a := θ.a
  b := θ.b
  A := charge s q.F
  start := by intro i; simp [charge,Triple.sum,ramp]
  drive := θ.boost
  restore := θ.restore
  total := fun t i => ⟨(capacity (q := q) s t i).1,(capacity (q := q) s t i).2.1⟩
  rate := fun t i => (capacity (q := q) s t i).2.2
  quiet := ended s h

#print axioms capacity
#print axioms ended
#print axioms circuit
end Draws
