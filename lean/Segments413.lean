import SampleCircuit
import LowerEnvelope
namespace Draws
open Energy
variable {q : Units}

def perTick (q : Units) := 24000000000*q.G
def scale (q : Units) := perTick q*q.F

theorem scalePos (q : Units) : 0 < scale q :=
  Int.mul_pos (Int.mul_pos (by decide) q.gp) (by have := q.fine; omega)

theorem scaleWidth (q : Units) (e : q.C = 1) : q.w = scale q*100 := by
  unfold Units.w scale perTick N
  rw [e,Int.mul_one,show (240000000:Int)*10000=24000000000*100 by decide]
  ac_rfl

theorem simpleStep (s : Starts) (b : Bounded s) (θ : Threshold q) (e : q.C = 1)
    {t u j : Nat} (l : t*q.F ≤ j) (h : j < u*q.F) (x y : Nat)
    (bx : x < 936000) (by' : y < 936000)
    (hi : (circuit s b θ).s j ≤ scale q*(max x y:Nat)) :
    let c := circuit s b θ
    c.s (j+1) ≤ scale q*(min x y:Nat) ∨
    c.s (j+1)-c.s j ≤ ((count s t u:Int)*413000000000-1200*(minD x y:Int))*q.G := by
  intro c
  have nn : 0 ≤ c.s j := Int.add_nonneg (c.range j false).1 (c.range j true).1
  change c.s j ≤ _ at hi
  let k := (c.s j/q.w).toNat
  have m : (k:Int) = c.s j/q.w := Int.toNat_of_nonneg
    (Int.ediv_nonneg nn (Int.le_of_lt q.wp))
  have z : (k:Int)*q.w ≤ c.s j ∧ c.s j < ((k:Int)+1)*q.w := by
    have := Int.emod_add_ediv (c.s j) q.w
    have := Int.emod_nonneg (c.s j) (Int.ne_of_gt q.wp)
    have := Int.emod_lt_of_pos (c.s j) q.wp
    rw [m,Int.add_mul,Int.one_mul,Int.mul_comm _ q.w]
    omega
  have maxk : k ≤ max x y / 100 := by
    have g := Int.le_trans z.1 hi
    rw [scaleWidth q e,Int.mul_left_comm] at g
    have := Int.le_of_mul_le_mul_left g (scalePos q)
    omega
  have small : max x y / 100 < 9360 := by omega
  have hk : k < 9360 := by omega
  have step := c.dissipation j k hk z.1 (Int.le_of_lt z.2)
  rw [e,Int.mul_one] at step
  have d : c.A (j+1) false-c.A j false+(c.A (j+1) true-c.A j true) ≤
      (count s t u:Int)*413000000000 := driveBound s l h
  by_cases g : min x y/100-1 ≤ k
  · right
    have o : (minD x y:Int) ≤ D k :=
      Int.le_trans (Int.ofNat_le.mpr (trough checkedLoss _ _ k g maxk small)) (lower checkedLoss _ hk)
    exact Int.le_trans step (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt q.gp))
  left
  have w : c.s (j+1) - c.s j ≤ q.w := by
    have f := q.fine
    have a := rateCap s t u
    have := (valid k hk).loss
    apply Int.le_trans step
    rw [Units.w,e,Int.mul_one,N]
    apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt q.gp)
    omega
  have a := Int.mul_le_mul_of_nonneg_left
    (show ((k:Int)+2)*100 ≤ ((min x y:Nat):Int) by omega) (Int.le_of_lt (scalePos q))
  rw [← Int.mul_assoc,Int.mul_right_comm,← scaleWidth q e,Int.mul_add,Int.mul_comm q.w 2] at a
  rw [Int.add_mul,Int.one_mul,Int.mul_comm (k:Int)] at z
  omega

#print axioms scaleWidth
#print axioms simpleStep
end Draws
