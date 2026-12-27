import Rates
namespace Energy

def upper (a b c w : Int) :=
  let e := max c (c+w*(2*b+w*a))
  if b > 0 && b+w*a < 0 then max e (c+(b*b-a-1)/(-a)) else e

def value (a b c u t : Int) := c*t*t + u*(2*b*t+u*a)

private theorem vertex {a b c w : Int} (t u : Int)
    (hp : 0 < t) (hw : 0 < w) (bp : 0 < b) (bw : b+w*a < 0) :
    value a b c u t ≤ upper a b c w*t*t := by
  have neg : a < 0 := by
    apply Int.lt_of_not_ge; intro h
    have := Int.mul_nonneg (Int.le_of_lt hw) h
    omega
  let q := (b*b-a-1)/(-a)
  have e : b*b ≤ -a*q := by
    have := Int.emod_lt_of_pos (b*b-a-1) (by omega : 0 < -a)
    have := Int.emod_add_ediv (b*b-a-1) (-a)
    unfold q; omega
  have n : 0 ≤ (b*t+u*a)*(b*t+u*a) := by
    rcases Int.le_total 0 (b*t+u*a) with h|h
    · exact Int.mul_nonneg h h
    exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have z := Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt (Int.mul_pos hp hp))
  have l : u*(2*b*t+u*a) ≤ q*t*t := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < -a by omega)
    simp only [show 2*b=b+b by omega,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm] at n z ⊢
    omega
  have h : c+q ≤ upper a b c w := by
    simp only [upper,decide_eq_true bp,decide_eq_true bw,Bool.and_self,↓reduceIte]
    exact Int.le_max_right _ _
  have := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)) (Int.le_of_lt hp)
  rw [Int.add_mul,Int.add_mul] at this
  unfold value
  omega

theorem quadratic (a b c : Int) {t w u : Int} (hp : 0 < t) (hw : 0 < w)
    (lo : 0 ≤ u) (hi : u ≤ w*t) :
    value a b c u t ≤ upper a b c w*t*t := by
  have c0 : c ≤ upper a b c w := by unfold upper; dsimp; split <;> omega
  have c1 : c+w*(2*b+w*a) ≤ upper a b c w := by unfold upper; dsimp; split <;> omega
  have p := Int.le_of_lt hp
  have l := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right c0 p) p
  have r := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right c1 p) p
  by_cases h : 2*b*t+u*a ≤ 0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos lo h
    unfold value; omega
  by_cases g : 0 ≤ 2*b*t+(w*t+u)*a
  · have e := Int.mul_nonneg (show 0 ≤ w*t-u by omega) g
    apply Int.le_trans _ r
    unfold value
    simp only [show 2*b=b+b by omega,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm] at e ⊢
    omega
  have an : a < 0 := by
    apply Int.lt_of_not_ge; intro ha
    have := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hw) p) ha
    rw [Int.add_mul] at g
    omega
  have ba : 0 < b := by
    apply Int.lt_of_not_ge; intro hb
    have := Int.mul_nonpos_of_nonneg_of_nonpos lo (Int.le_of_lt an)
    have := Int.mul_nonpos_of_nonpos_of_nonneg (show 2*b ≤ 0 by omega) p
    omega
  have bb : b+w*a < 0 := by
    apply Int.lt_of_not_ge; intro hb
    have v := Int.mul_nonneg hb p
    have u' := Int.mul_le_mul_of_nonpos_right hi (Int.le_of_lt an)
    rw [Int.add_mul] at g v
    rw [Int.mul_right_comm w t a] at g u'
    rw [Int.mul_assoc 2] at g
    omega
  exact vertex t u hp hw ba bb

#print axioms quadratic
end Energy
