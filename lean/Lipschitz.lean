import Field
namespace Latch
namespace Analysis

def near (k x y d : Int) := k*(x-y) ≤ d ∧ k*(y-x) ≤ d

theorem squareOne {k x y d U : Int} (hk : 0 < k) (p : 0 < U) (pd : 0 ≤ d)
    (hx : x ≤ 3*U) (h : k*(x-y) ≤ d) :
    k*(posSq x-posSq y) ≤ 6*U*d := by
  by_cases e : x ≤ y
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hk)
      (show posSq x-posSq y ≤ 0 by have := squareMono e; omega)
    have := Int.mul_nonneg (show 0 ≤ 6*U by omega) pd
    omega
  let a := max 0 x
  let b := max 0 y
  have h1 := Int.mul_le_mul_of_nonneg_left (show a-b ≤ x-y by unfold a b; omega) (Int.le_of_lt hk)
  have h2 := Int.mul_le_mul (show a+b ≤ 6*U by unfold a b; omega) (Int.le_trans h1 h)
    (Int.mul_nonneg (Int.le_of_lt hk) (show 0 ≤ a-b by unfold a b; omega)) (show 0 ≤ 6*U by omega)
  have eq : posSq x-posSq y = (a+b)*(a-b) := by
    change a*a-b*b=_
    rw [Int.add_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm b a]
    omega
  rw [eq,Int.mul_left_comm]
  exact h2

theorem sqNear {k x y d U : Int} (hk : 0 < k) (p : 0 < U) (pd : 0 ≤ d)
    (hx : x ≤ 3*U) (hy : y ≤ 3*U) (h : near k x y d) :
    near k (posSq x) (posSq y) (6*U*d) :=
  ⟨squareOne hk p pd hx h.1,squareOne hk p pd hy h.2⟩

theorem channelNear {k x y w z U : Int} (hk : 0 < k) (p : 0 < U)
    (hx : x ≤ 2*U) (hy : y ≤ 2*U) (hw : -U ≤ w) (hz : -U ≤ z)
    (a : near k x y (3*U)) (b : near k w z (3*U)) :
    near k (channel x w) (channel y z) (54*(U*U)) := by
  have m := sqNear hk p (by omega) (by omega) (by omega) a
  have u : near k (x-w) (y-z) (6*U) := by
    simp only [near,Int.mul_sub] at a b ⊢
    omega
  have n := sqNear hk p (by omega) (by omega) (by omega) u
  simp only [near,channel,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm U 3,Int.mul_left_comm U 6] at m n ⊢
  omega

abbrev PairFn := Bool → Int
abbrev Curve := Nat → PairFn

def drift (i : Bool) (U a b : Int) (x : PairFn) :=
  1200*field i U a b (x i) (x (!i))

def Rails (U : Int) (x : PairFn) := ∀ i, 0 ≤ x i ∧ x i ≤ 2*U

theorem lipschitz {k U a b : Int} (hk : 0 < k) (p : 0 < U) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : PairFn} (hx : Rails U x) (hy : Rails U y) (h : ∀ i, near k (x i) (y i) (3*U))
    (i : Bool) : near k (drift i U a b x) (drift i U a b y) (6350400*(U*U)) := by
  have := hx i
  have := hx (!i)
  have := hy i
  have := hy (!i)
  have d := h i
  have g := h (!i)
  have u : near k (x (!i)-a) (y (!i)-a) (3*U) := by simp only [near,Int.mul_sub] at g ⊢; omega
  have v : near k (U-x i) (U-y i) (3*U) := by simp only [near,Int.mul_sub] at d ⊢; omega
  have w : near k (U-x (!i)-b) (U-y (!i)-b) (3*U) := by simp only [near,Int.mul_sub] at g ⊢; omega
  have c := channelNear hk p (by omega) (by omega) (by omega) (by omega) u v
  have e := channelNear hk p (by omega) (by omega) (by omega) (by omega) w d
  cases i <;> simp [near,drift,field,Int.mul_sub,
    Int.mul_left_comm k 1200,Int.mul_left_comm k 42,Int.mul_left_comm k 56] at c e ⊢ <;> omega

#print axioms lipschitz
end Analysis
end Latch
