import Path
namespace Energy
variable {q : Units}

theorem totalAppend (f : Nat → Int) (l r : List Nat) :
    total f (l++r) = total f l + total f r := by
  induction l with
  | nil => simp [total]
  | cons j l ih => simp only [List.cons_append,total,ih,Int.add_assoc]

theorem nextSum (f : Nat → Int) (j : Nat) :
    total f (List.range (j+1)) = total f (List.range j)+f j := by
  rw [List.range_succ,totalAppend,total,total,Int.add_zero]

def paid (q : Units) (j : Nat) := 100*total M (List.range j)*(q.w-q.skipWidth)

theorem paysNext (x : Path q) (j : Nat) (h : j < 9360)
    (before : ∀ t, (j:Int)*q.w ≤ x.s t → paid q j ≤ spent x t)
    (t : Nat) (l : (j:Int)*q.w ≤ x.s t) :
    paid q j + 100*M j*(min (x.s t) (((j:Int)+1)*q.w) - (j:Int)*q.w - q.skipWidth) ≤ spent x t := by
  have m := (valid j h).positive
  have pos : 0 ≤ 100*M j := by omega
  have entry (k : Nat) (hk : (j:Int)*q.w ≤ x.s k) (b : x.s k-(j:Int)*q.w ≤ q.skipWidth) :
      paid q j + 100*M j*(min (x.s k) (((j:Int)+1)*q.w) - (j:Int)*q.w - q.skipWidth) ≤ spent x k := by
    have e := before k hk
    have := Int.mul_nonpos_of_nonneg_of_nonpos pos
      (show min (x.s k) (((j:Int)+1)*q.w) - (j:Int)*q.w - q.skipWidth ≤ 0 by omega)
    omega
  induction t with
  | zero =>
    have := Int.mul_nonneg (show 0 ≤ (j:Int) by omega) (Int.le_of_lt q.wp)
    have := q.sp
    have := x.start
    exact entry _ l (by omega)
  | succ t ih =>
    by_cases k : (j:Int)*q.w ≤ x.s t
    · have a := ih k
      have b := more x t
      let v := ((j:Int)+1)*q.w
      by_cases r : v ≤ x.s t
      · have g := Int.mul_le_mul_of_nonneg_left
          (show min (x.s (t+1)) v - (j:Int)*q.w - q.skipWidth ≤
            min (x.s t) v - (j:Int)*q.w - q.skipWidth by omega) pos
        unfold v at g
        omega
      have step := costStep x t j h k (by unfold v at r; omega)
      have add := Int.mul_le_mul_of_nonneg_left
        (show min (x.s (t+1)) v - (j:Int)*q.w - q.skipWidth ≤
          (min (x.s t) v - (j:Int)*q.w - q.skipWidth) + (x.s (t+1)-x.s t) by omega) pos
      rw [Int.mul_add] at add
      unfold v at add
      omega
    have u := Int.mul_le_mul_of_nonneg_right (show (j:Int) ≤ 9360 by omega) (Int.le_of_lt q.wp)
    have := overshoot x t (by omega)
    exact entry _ l (by omega)

theorem pays (x : Path q) (j : Nat) (h : j ≤ 9360) (t : Nat) (l : (j:Int)*q.w ≤ x.s t) :
    paid q j ≤ spent x t := by
  induction j generalizing t with
  | zero =>
    have u := (x.rise t).1
    have v := (x.fall t).1
    have e := Int.mul_nonneg (show 0 ≤ H by decide) (show 0 ≤ 42*x.A t+100*x.B t by omega)
    simpa only [paid,List.range_zero,total,Int.mul_zero,Int.zero_mul,spent] using
      Int.mul_nonneg e (Int.le_of_lt q.gp)
  | succ j ih =>
    rw [Int.ofNat_succ] at l
    have b := q.wp
    have a := paysNext x j h (ih (by omega)) t (by rw [Int.add_mul,Int.one_mul] at l; omega)
    rw [Int.min_eq_right l,Int.add_mul,Int.one_mul,
      show (j:Int)*q.w+q.w-(j:Int)*q.w=q.w by omega] at a
    rw [paid,nextSum,Int.mul_add,Int.add_mul]
    exact a

theorem below (x : Path q) (t : Nat) : x.s t < 9360*q.w := by
  apply Int.lt_of_not_ge
  intro h
  have a := pays x 9360 (by decide) t h
  have z := q.price
  rw [totals.1] at z
  have := (x.rise t).2
  have := (x.fall t).2
  have b : spent x t ≤ H*(42*q.cap+100*q.cap)*q.G := by
    apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt q.gp)
    apply Int.mul_le_mul_of_nonneg_left _ (by decide)
    omega
  exact Int.not_le_of_gt z (Int.le_trans a b)

#print axioms pays
#print axioms below
end Energy
