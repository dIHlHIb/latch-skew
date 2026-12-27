import StripField
namespace Energy
open Latch

theorem noDrive (T x z : Int) (hx : 0 ≤ x) (hz : 0 ≤ z) (h : x+z ≤ 3200*T) :
    drift T x z ≤ 0 := by
  have a := squareMono (show N*T-z-3800*T-x ≤ N*T-z-3800*T by omega)
  have b := squareMono (show N*T-x-3800*T-z ≤ N*T-x-3800*T by omega)
  have c : posSq (x-3200*T) = 0 := by
    unfold posSq; rw [Int.max_eq_left (by omega),Int.zero_mul]
  have d : posSq (z-3200*T) = 0 := by
    unfold posSq; rw [Int.max_eq_left (by omega),Int.zero_mul]
  have nn (u : Int) : 0 ≤ posSq u := Int.mul_nonneg (by omega) (by omega)
  have := nn (z-3200*T-(N*T-x))
  have := nn (x-3200*T-(N*T-z))
  simp only [drift,field,channel,Bool.false_eq_true,↓reduceIte,c,d]
  omega

def worst (i : Int) := top i + 98*max 0 (6201-i)*max 0 (6201-i)
theorem lossFormula (i : Int) :
    loss i = if i ≤ 3200 then max 0 (-worst i) else -worst i := by
  rfl

theorem adverse (i T x z : Int) (pos : 0 < i) (tp : 0 < T)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (lo : (i-1)*T ≤ x+z) (hi : x+z ≤ i*T) :
    drift T x z ≤ -loss i*T*T := by
  have e : drift T x z ≤ worst i*T*T := combined i T x z pos tp hx hz lo hi
  rw [lossFormula]
  split
  · rename_i low
    have := noDrive T x z hx hz
      (Int.le_trans hi (Int.mul_le_mul_of_nonneg_right low (Int.le_of_lt tp)))
    by_cases k : worst i ≤ 0
    · rw [Int.max_eq_right (by omega),Int.neg_neg]; exact e
    rw [Int.max_eq_left (by omega),Int.neg_zero,Int.zero_mul,Int.zero_mul]
    exact this
  rw [Int.neg_neg]
  exact e

-- Voltages and all four thresholds are in units of 1/(10000*T) V.
theorem physicalLoss (j : Nat) (hj : j < 9360) (T x z a b c e : Int)
    (tp : 0 < T) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (ha : 3200*T ≤ a) (hb : b ≤ 3800*T) (hc : 3200*T ≤ c) (he : e ≤ 3800*T)
    (lo : (j:Int)*T ≤ x+z) (hi : x+z ≤ ((j:Int)+1)*T) :
    field false (N*T) a b x z + field true (N*T) c e z x ≤ -D j*T*T := by
  have h := Int.mul_le_mul_of_nonneg_right (show (j:Int)+1 ≤ N by unfold N; omega) (Int.le_of_lt tp)
  have l := gateMono false hx (show x ≤ N*T by omega) (Int.le_refl z) ha hb
  have r := gateMono true hz (show z ≤ N*T by omega) (Int.le_refl x) hc he
  exact Int.le_trans (Int.add_le_add l r)
    (adverse ((j:Int)+1) T x z (by omega) tp hx hz (by simpa using lo) hi)

example :
    field false (N*2) 6410 7590 10000 1000 + field true (N*2) 6410 7590 1000 10000 ≤
      -D 5499*2*2 :=
  physicalLoss 5499 (by decide) 2 10000 1000 6410 7590 6410 7590
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms adverse
#print axioms physicalLoss
end Energy
