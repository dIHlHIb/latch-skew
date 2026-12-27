import Segments413
namespace Draws
open Energy
variable {q : Units}

theorem slope {r t u x y : Nat} (ok : line r t u x y = true) (q : Units) :
    ((u-t:Nat):Int)*(((r:Int)*413000000000 - 1200*(minD x y:Int))*q.G) ≤
      perTick q*((y:Int)-x) := by
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a := Int.ofNat_le.mpr ok.2
  simp only [Int.natCast_add,Int.natCast_mul] at a
  let d : Int := ↑(u-t:Nat)
  have e : 100*(d*((r:Int)*4130000000 - 12*(minD x y:Int))) ≤
      100*(240000000*((y:Int)-x)) := by
    change (x:Int)*240000000 + (r:Int)*4130000000*d ≤
      (y:Int)*240000000 + 12*(minD x y:Int)*d at a
    rw [Int.mul_sub d,Int.mul_comm d,Int.mul_comm d,Int.mul_sub 240000000,
      Int.mul_comm 240000000,Int.mul_comm 240000000]
    omega
  have z := Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt q.gp)
  rw [show (r:Int)*413000000000 - 1200*(minD x y:Int) =
    100*((r:Int)*4130000000-12*(minD x y:Int)) by omega]
  unfold perTick
  rw [show (24000000000:Int)=100*240000000 by decide]
  calc
    _ = 100*(d*((r:Int)*4130000000-12*(minD x y:Int)))*q.G := by unfold d; ac_rfl
    _ ≤ _ := z
    _ = _ := by ac_rfl

def interpolate (q : Units) (d x y n : Nat) :=
  (d:Int)*(scale q*x)+(n:Int)*(perTick q*((y:Int)-x))

theorem last (q : Units) (d x y : Nat) :
    interpolate q d x y (d*q.F) = (d:Int)*(scale q*y) := by
  unfold interpolate
  have e : ((d*q.F:Nat):Int)*(perTick q*((y:Int)-x)) = (d:Int)*(scale q*((y:Int)-x)) := by
    rw [Int.natCast_mul]; unfold scale; ac_rfl
  rw [e,Int.mul_sub,Int.mul_sub]
  omega

theorem between (q : Units) (d x y n : Nat) (hn : n ≤ d*q.F) :
    (d:Int)*(scale q*(min x y:Nat)) ≤ interpolate q d x y n ∧
    interpolate q d x y n ≤ (d:Int)*(scale q*(max x y:Nat)) := by
  have f := last q d x y
  unfold interpolate at *
  have p : 0 ≤ perTick q := Int.le_of_lt (Int.mul_pos (by decide) q.gp)
  have np : 0 ≤ (n:Int) := by omega
  have ne : (n:Int) ≤ ↑(d*q.F:Nat) := by omega
  by_cases h : x ≤ y
  · have l := Int.mul_nonneg p (show 0 ≤ (y:Int)-x by omega)
    have := Int.mul_nonneg np l
    have := Int.mul_le_mul_of_nonneg_right ne l
    rw [Nat.min_eq_left h,Nat.max_eq_right h]
    omega
  have l := Int.mul_nonpos_of_nonneg_of_nonpos p (show (y:Int)-x ≤ 0 by omega)
  have := Int.mul_nonpos_of_nonneg_of_nonpos np l
  have := Int.mul_le_mul_of_nonpos_right ne l
  rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)]
  omega

theorem knot (s : Starts) (b : Bounded s) (θ : Threshold q) (e : q.C = 1)
    {t u x y : Nat} (bx : x < 936000)
    (ok : line (count s t u) t u x y = true)
    (start : (circuit s b θ).s (t*q.F) ≤ scale q*x) :
    (circuit s b θ).s (u*q.F) ≤ scale q*y := by
  have g := slope ok q
  have a := ok
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at a
  let d := u-t
  have dt : 0 < (d:Int) := by unfold d; omega
  have edge : t*q.F + d*q.F = u*q.F := by rw [← Nat.add_mul,show t+d=u by unfold d; omega]
  let c := circuit s b θ
  have all (n : Nat) (hn : n ≤ d*q.F) :
      (d:Int)*c.s (t*q.F+n) ≤ interpolate q d x y n := by
    induction n with
    | zero =>
      simpa [interpolate] using Int.mul_le_mul_of_nonneg_left start (Int.le_of_lt dt)
    | succ n ih =>
      have l := ih (by omega)
      have h := Int.le_of_mul_le_mul_left
        (Int.le_trans l (between q d x y n (by omega)).2) dt
      have r := simpleStep s b θ e (t := t) (u := u) (j := t*q.F+n)
        (by omega) (by omega) x y bx a.1.2 h
      rcases r with r|r
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left r (Int.le_of_lt dt))
          (between q d x y (n+1) hn).1
      have inc := Int.le_trans (Int.mul_le_mul_of_nonneg_left r (Int.le_of_lt dt)) g
      rw [Int.mul_sub] at inc
      unfold interpolate at l ⊢
      rw [← Nat.add_assoc,Int.ofNat_succ,Int.add_mul,Int.one_mul]
      unfold c at l ⊢
      omega
  have z := all _ (Nat.le_refl _)
  rw [edge,last] at z
  exact Int.le_of_mul_le_mul_left z dt

#print axioms slope
#print axioms between
#print axioms knot
end Draws
