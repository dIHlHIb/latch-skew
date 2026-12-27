import ScalarLines
namespace Draws
open Energy

variable {q : Units}

theorem endSafe (s : Starts) (b : Bounded s) (θ : Threshold q) (e : q.C = 1)
    (ws : List Nat) {t x : Nat} (bx : x < 936000)
    (ok : follow s ws t x = true) (start : (circuit s b θ).s (t*q.F) ≤ scale q*x) :
    (circuit s b θ).s q.stop < 9360*q.w := by
  induction ws generalizing t x with
  | nil =>
    simp [follow] at ok
    subst t
    apply Int.lt_of_le_of_lt start
    rw [scaleWidth q e,Int.mul_left_comm]
    exact Int.mul_lt_mul_of_pos_left (by omega) (scalePos q)
  | cons w ws ih =>
    simp only [follow,Bool.and_eq_true] at ok
    have a := knot s b θ e bx ok.1 start
    have z := ok.1
    simp only [line,Bool.and_eq_true,decide_eq_true_eq] at z
    exact ih z.1.2 ok.2 a

def tail (s : Starts) (b : Bounded s) (θ : Threshold q) (e : q.C = 1) (h : Safe s) :
    Tail q where
  s := (circuit s b θ).s
  nonneg := fun t => Int.add_nonneg ((circuit s b θ).range t false).1 ((circuit s b θ).range t true).1
  initial := by
    obtain ⟨ws,ok⟩ := h
    apply endSafe s b θ e ws (by decide : 0 < 936000) ok
    rw [Nat.zero_mul,Int.natCast_zero,Int.mul_zero]
    exact Int.le_refl _
  loss := by
    intro t j ht hj l u
    let c := circuit s b θ
    have a := c.dissipation t j hj l u
    rw [c.quiet t ht false,c.quiet t ht true,Int.sub_self,Int.sub_self,Int.add_zero,
      Int.zero_sub,Int.neg_mul] at a
    exact a

theorem safeRead (s : Starts) (b : Bounded s) (θ : Threshold q) (e : q.C = 1) (h : Safe s)
    (t : Nat) (ht : 88651*q.F ≤ t) (i : Bool) :
    5*(circuit s b θ).flow t i ≤ q.U := by
  let c := circuit s b θ
  have z : c.flow t false + c.flow t true ≤ 2000*q.w := afterStop (tail s b θ e h) t ht
  have := (c.range t false).1
  have := (c.range t true).1
  change 5*c.flow t i ≤ N*q.w
  unfold N
  cases i <;> omega

#print axioms endSafe
#print axioms safeRead
end Draws
