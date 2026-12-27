import Cuts
import Scale
namespace Energy
open Latch

theorem upperEdge (i T x : Int) (pos : 0 < i) (tp : 0 < T)
    (l : 0 ≤ x) (r : x ≤ i*T) :
    42*posSq (i*T-x-3200*T) - 56*posSq (6200*T-(i*T-x)) +
      56*posSq (x-3200*T) - 42*posSq (6200*T-x) ≤ top i*T*T := by
  obtain ⟨p,q,m,pq,le,ge,out⟩ := bracketCuts i T x pos tp l r
  have u := List.of_mem_zip m
  have a := u.1
  have b := List.mem_of_mem_tail u.2
  simp only [cuts,List.mem_mergeSort,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at a b
  have good (y : Int) (hy : y ∈ [0,i,i-3200,i-6200,3200,6200]) : y ≤ p ∨ q ≤ y := by
    by_cases k : 0 ≤ y ∧ y ≤ i
    · exact out y (by simp [cuts,hy,k.1,k.2])
    omega
  have v : ∀ t ∈ hinges i, (t.2.1 = 1 ∨ t.2.1 = -1) ∧ (t.2.2 ≤ p ∨ q ≤ t.2.2) := by
    simp [hinges,good (i-3200) (by simp),good (i-6200) (by simp),
      good 3200 (by simp),good 6200 (by simp)]
  have t := Int.le_trans (pieceBound i p q x T v pq tp le ge)
    (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right (topBound i pq m) (Int.le_of_lt tp)) (Int.le_of_lt tp))
  simp only [termsAt,hinges,termValue,Int.neg_one_mul,Int.one_mul,Int.sub_mul] at t
  rw [show -(x-(i*T-3200*T))=i*T-x-3200*T by omega,
    show x-(i*T-6200*T)=6200*T-(i*T-x) by omega,
    show -(x-6200*T)=6200*T-x by omega] at t
  omega

theorem correction (i T x z : Int) (tp : 0 < T) (lo : (i-1)*T ≤ x+z) :
    posSq (6200*T-(x+z)) ≤ max 0 (6201-i)*max 0 (6201-i)*T*T := by
  rw [Int.sub_mul,Int.one_mul] at lo
  have e := squareMono (show 6200*T-(x+z) ≤ T*(6201-i) by
    rw [Int.mul_sub,Int.mul_comm T i,Int.mul_comm T 6201]; omega)
  rw [posSqScale _ _ (Int.le_of_lt tp)] at e
  unfold posSq at e
  rw [show T*T*(max 0 (6201-i)*max 0 (6201-i)) =
    max 0 (6201-i)*max 0 (6201-i)*T*T by ac_rfl] at e
  exact e

def drift (T x z : Int) :=
  field false (N*T) (3200*T) (3800*T) x z + field true (N*T) (3200*T) (3800*T) z x

theorem combined (i T x z : Int) (pos : 0 < i) (tp : 0 < T)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (lo : (i-1)*T ≤ x+z) (hi : x+z ≤ i*T) :
    drift T x z ≤ (top i + 98*max 0 (6201-i)*max 0 (6201-i))*T*T := by
  have e := upperEdge i T x pos tp hx (by omega)
  have c := correction i T x z tp lo
  have := squareMono (show z-3200*T ≤ i*T-x-3200*T by omega)
  have := squareMono (show 6200*T-(i*T-x) ≤ 6200*T-z by omega)
  have nn (u : Int) : 0 ≤ posSq u := Int.mul_nonneg (by omega) (by omega)
  have := nn (z-3200*T-(10000*T-x))
  have := nn (x-3200*T-(10000*T-z))
  have a (u : Int) : 10000*T-u-3800*T = 6200*T-u := by omega
  simp only [drift,field,Bool.false_eq_true,↓reduceIte,N,channel,a,
    show 6200*T-z-x=6200*T-(x+z) by omega,show 6200*T-x-z=6200*T-(x+z) by omega,
    Int.add_mul]
  rw [show 98*max 0 (6201-i)*max 0 (6201-i)*T*T =
      98*(max 0 (6201-i)*max 0 (6201-i)*T*T) by ac_rfl]
  omega

#print axioms upperEdge
#print axioms correction
#print axioms combined
end Energy
