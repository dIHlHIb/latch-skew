import Lipschitz
namespace Latch.Analysis

-- An integral equation with cumulative injection A and M steps per ps.
structure System where
  U : Int
  M : Nat
  a : PairFn
  b : PairFn
  A : Curve
  up : 0 < U
  ap : ∀ i, 0 ≤ a i
  bp : ∀ i, 0 ≤ b i

namespace System
variable (s : System)
def W := 240000*s.U*s.M
def budget := s.W*s.U
def change := 6350400*(s.U*s.U)
def sum (x : Curve) (t : Nat) (i : Bool) :=
  (List.range t).foldl (fun y j => y+drift i s.U (s.a i) (s.b i) (x j)) 0

def Good (x : Curve) (k : Int) (endTime : Nat) :=
  ∀ t, t ≤ endTime → ∀ i, near k (s.sum x t i) (s.W*(x t i-s.A t i)) s.budget

theorem wp (fine : 128 ≤ s.M) : 0 < s.W :=
  Int.mul_pos (Int.mul_pos (by decide) s.up) (by omega)

theorem budgetPos (fine : 128 ≤ s.M) : 0 < s.budget := Int.mul_pos (s.wp fine) s.up

theorem next (x : Curve) (t : Nat) (i : Bool) :
    s.sum x (t+1) i = s.sum x t i + drift i s.U (s.a i) (s.b i) (x t) := by
  unfold sum
  rw [List.range_succ,List.foldl_append]
  rfl

theorem half {k d e B : Int} (p : 0 ≤ B) (h : near (2*k) d e B) :
    near k d e B := by
  simp only [near,Int.mul_assoc] at h ⊢
  omega

theorem states {x y : Curve} {k : Int} {endTime t : Nat} (fine : 128 ≤ s.M)
    (gx : s.Good x k endTime) (gy : s.Good y k endTime) (ht : t ≤ endTime)
    (bound : ∀ i, near k (s.sum x t i) (s.sum y t i) s.budget) (i : Bool) :
    near k (x t i) (y t i) (3*s.U) := by
  have a := gx t ht i
  have b := gy t ht i
  have c := bound i
  simp only [near,budget,Int.mul_sub,Int.mul_left_comm k s.W] at a b c
  constructor <;> apply Int.le_of_mul_le_mul_left _ (s.wp fine) <;>
    rw [Int.mul_left_comm s.W 3,Int.mul_sub,Int.mul_sub] <;> omega

theorem short {n : Nat} (h : n ≤ s.M/64) : 2*((n:Int)*s.change) ≤ s.budget := by
  have := Int.mul_le_mul_of_nonneg_right (show 64*(n:Int) ≤ s.M by omega)
    (Int.le_of_lt (Int.mul_pos s.up s.up))
  have := Int.mul_nonneg (show 0 ≤ (n:Int) by omega) (Int.le_of_lt (Int.mul_pos s.up s.up))
  simp only [change,budget,W,Int.mul_assoc,Int.mul_left_comm (n:Int) 6350400,
    Int.mul_left_comm s.U (s.M:Int)] at *
  omega

theorem extend {x y : Curve} {k : Int} {endTime t : Nat} (fine : 128 ≤ s.M)
    (kp : 0 < k) (rx : ∀ j, j ≤ endTime → Rails s.U (x j)) (ry : ∀ j, j ≤ endTime → Rails s.U (y j))
    (gx : s.Good x k endTime) (gy : s.Good y k endTime)
    (start : ∀ i, near (2*k) (s.sum x t i) (s.sum y t i) s.budget)
    {n : Nat} (count : n ≤ s.M/64) (ht : t+n ≤ endTime) :
    ∀ i, near k (s.sum x (t+n) i) (s.sum y (t+n) i) s.budget := by
  have weak (j : Nat) (c : j ≤ s.M/64) {a b : Int}
      (h : near (2*k) a b (s.budget+2*((j:Int)*s.change))) : near k a b s.budget := by
    have := s.short c
    simp only [near,Int.mul_assoc 2 k] at h ⊢
    omega
  have strong : ∀ i, near (2*k) (s.sum x (t+n) i) (s.sum y (t+n) i)
      (s.budget+2*((n:Int)*s.change)) := by
    induction n with
    | zero => simpa using start
    | succ n ih =>
      have l := ih (by omega) (by omega)
      have st := s.states fine gx gy (t := t+n) (by omega) (fun i => weak n (by omega) (l i))
      intro i
      have d : near k (drift i s.U (s.a i) (s.b i) (x (t+n)))
          (drift i s.U (s.a i) (s.b i) (y (t+n))) s.change :=
        lipschitz kp s.up (s.ap i) (s.bp i) (rx _ (by omega)) (ry _ (by omega)) st i
      have a := l i
      rw [← Nat.add_assoc,s.next,s.next,Int.ofNat_succ,Int.add_mul,Int.one_mul]
      simp only [near,Int.mul_sub,Int.mul_add,Int.mul_assoc 2 k] at d a ⊢
      omega
  exact fun i => weak n count (strong i)

#print axioms states
#print axioms extend
end System
end Latch.Analysis
