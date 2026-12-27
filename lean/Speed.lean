import Uniform
namespace Latch.Analysis
open Energy

theorem slow413 {p : Setup} {q : Grid p} (r : Input q)
    (h : q.H = 240000*V*p.m) (rates : boundedRates r) :
    Slow (model r) r.solution := by
  refine ⟨R,by decide,unitEq q h,?_⟩
  intro t i
  have := changeBound r h rates t i
  have : 0 < R := by decide
  omega

variable {q : Units}
def unit (q : Units) := 240000*N*N*q.C*q.G

theorem level (q : Units) : q.U = unit q*((1000*q.F:Nat):Int) := by
  unfold Units.U Units.w unit
  rw [Int.natCast_mul,show ((1000:Nat):Int)=1000 by decide,show (240000000:Int)=240000*1000 by decide]
  ac_rfl

theorem chunk (q : Units) : q.W*unit q = 240000*(q.U*q.U) := by
  conv => rhs; rhs; rhs; rw [level]
  unfold Units.W
  rw [Int.natCast_mul,show ((1000:Nat):Int)=1000 by decide,show (240000000:Int)=240000*1000 by decide]
  ac_rfl

theorem driftBounds (c : Circuit q) (t : Nat) (i : Bool) :
    -(5*(q.W*unit q)) ≤ c.current i (c.flow t) ∧ c.current i (c.flow t) ≤ 5*(q.W*unit q) := by
  have := c.range t i
  have := c.range t (!i)
  have := (c.drive i).1
  have := (c.restore i).1
  have := q.wp
  have p := Int.le_of_lt q.up
  have := channelBound (x := c.flow t (!i)-c.a i) (w := q.U-c.flow t i) (by omega) (by omega) p
  have := channelBound (x := q.U-c.flow t (!i)-c.b i) (w := c.flow t i) (by omega) (by omega) p
  have := Int.mul_nonneg p p
  rw [chunk]
  cases i <;> simp [Circuit.current,field] at * <;> omega

theorem slowFlow (c : Circuit q) (a : ∀ t i, c.A (t+1) i - c.A t i ≤ 240000*N*N*q.C)
    (t : Nat) (i : Bool) :
    -(6*unit q) ≤ c.flow (t+1) i-c.flow t i ∧ c.flow (t+1) i-c.flow t i ≤ 6*unit q := by
  have h := Int.mul_le_mul_of_nonneg_right (a t i) (Int.le_of_lt q.gp)
  change _ ≤ unit q at h
  have p := Int.mul_nonneg (c.rate t i) (Int.le_of_lt q.gp)
  have e := c.truncation t i
  have d := driftBounds c t i
  have b : c.flow (t+1) i-c.flow t i-(c.A (t+1) i-c.A t i)*q.G ≤ 5*unit q := by
    apply Int.le_of_mul_le_mul_left _ q.positive
    rw [Int.mul_left_comm q.W 5]
    omega
  have l : c.flow t i-5*unit q ≤
      (q.W*c.flow t i+c.current i (c.flow t))/q.W := by
    apply (Int.le_ediv_iff_mul_le q.positive).mpr
    rw [Int.mul_comm _ q.W,Int.mul_sub,Int.mul_left_comm q.W 5]
    omega
  refine ⟨?_,by omega⟩
  rw [Circuit.flow]
  omega

theorem slow401 (s : Sources q) : Slow (Energy.model s) s.circuit.flow := by
  refine ⟨unit q,Int.mul_pos (Int.mul_pos (by decide) q.cp) q.gp,level q,slowFlow _ ?_⟩
  intro t i
  apply Int.le_trans (s.supply t i).2.2.2
  apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt q.cp)
  cases i <;> decide

theorem slowDraw (s : Draws.Starts) (b : Draws.Bounded s) (θ : Draws.Threshold q) :
    Slow (Draws.model (Draws.circuit s b θ)) (Draws.circuit s b θ).flow := by
  let c := Draws.circuit s b θ
  refine ⟨unit q,Int.mul_pos (Int.mul_pos (by decide) q.cp) q.gp,level q,slowFlow _ ?_⟩
  intro t i
  have r : t < (t+1)*q.F := by
    have := Nat.mul_le_mul_left (t+1) (show 1 ≤ q.F by have := q.fine; omega)
    omega
  have m := Draws.driveBound s (show 0*q.F ≤ t by simp) r
  have h := Draws.rateCap s 0 (t+1)
  change c.A (t+1) false-c.A t false+(c.A (t+1) true-c.A t true) ≤ _ at m
  have := c.rate t true
  have := c.rate t false
  have := q.cp
  change c.A (t+1) i-c.A t i ≤ 240000*N*N*q.C
  unfold N
  cases i <;> omega

#print axioms slow413
#print axioms slow401
#print axioms slowDraw
end Latch.Analysis
