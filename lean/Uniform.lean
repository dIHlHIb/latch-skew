import Persistence
namespace Latch.Analysis

-- Values in adjacent cells of a common time partition agree to 1/k V.
-- The two grids and evaluation points are independent.
def cell (M k a t : Nat) :=
  a*M/(96*k) ≤ t ∧ t ≤ (a+2)*M/(96*k)

def Uniform (s : Nat → System) (x : Nat → Curve) :=
  ∀ H k : Nat, 0 < k → ∃ N, ∀ n m, N ≤ n → N ≤ m →
    ∀ a, a ≤ H*(96*k) → ∀ t v, cell (s n).M k a t → cell (s m).M k a v → ∀ i,
      near k ((s m).U*x n t i) ((s n).U*x m v i) ((s n).U*(s m).U)

def Slow (s : System) (x : Curve) :=
  ∃ D : Int, 0 < D ∧ s.U = D*s.M ∧ ∀ t i,
    -(6*D) ≤ x (t+1) i-x t i ∧ x (t+1) i-x t i ≤ 6*D

theorem closeCell {s : System} {x : Curve} (h : Slow s x) {k a t : Nat}
    (p : 0 < k) (fine : 96*k ≤ s.M) (c : cell s.M k a t) (i : Bool) :
    near (4*k) (x t i) (x (a*s.M/(96*k)) i) s.U := by
  obtain ⟨D,d,e,l⟩ := h
  have w (j n : Nat) : -(6*D*(n:Int)) ≤ x (j+n) i-x j i ∧ x (j+n) i-x j i ≤ 6*D*(n:Int) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := l (j+n) i
      rw [← Nat.add_assoc,Int.ofNat_succ,Int.mul_add,Int.mul_one]
      omega
  let j := a*s.M/(96*k)
  have cnt : 24*k*(t-j) ≤ s.M := by
    have z := (gridTimes (b := 96*k) (a := a) (c := a+2) (by omega) (by omega) s.M).2
    rw [show a+2-a=2 by omega] at z
    have b := Nat.mul_le_mul_left (96*k) (Nat.sub_le_sub_right c.2 j)
    unfold j at *
    simp only [Nat.mul_assoc] at b z ⊢
    omega
  have z := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr cnt) (Int.le_of_lt d)
  have b := w j (t-j)
  rw [Nat.add_sub_of_le c.1] at b
  have m : (0:Int) ≤ 4*k := by omega
  have r := Int.mul_le_mul_of_nonneg_left b.2 m
  have u := Int.mul_le_mul_of_nonneg_left b.1 m
  have eq : 4*(k:Int)*(6*D*((t-j:Nat):Int)) = D*((24*k*(t-j):Nat):Int) := by
    simp only [Int.natCast_mul]
    rw [show ((24:Nat):Int)=4*6 by decide]
    ac_rfl
  rw [eq] at r
  rw [Int.mul_neg,eq] at u
  rw [e]
  change near _ _ (x j i) _
  unfold near
  rw [← Int.neg_sub (x t i),Int.mul_neg]
  omega

theorem sameDigit {x y U V : Int} {k : Nat} (p : 0 < U) (q : 0 < V)
    (rx : 0 ≤ x) (ry : 0 ≤ y) (h : digit U x (4*k) = digit V y (4*k)) :
    near (4*k) (V*x) (U*y) (U*V) := by
  have bounds (u z : Int) (pu : 0 < u) (pz : 0 ≤ z) :
      u*(digit u z (4*k):Int) ≤ 4*k*z ∧ 4*k*z ≤ u*(digit u z (4*k):Int)+u := by
    unfold digit
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (Int.mul_nonneg (by omega) pz) (Int.le_of_lt pu))]
    have := Int.emod_add_ediv (((4*k:Nat):Int)*z) u
    have := Int.emod_nonneg (((4*k:Nat):Int)*z) (Int.ne_of_gt pu)
    have := Int.emod_lt_of_pos (((4*k:Nat):Int)*z) pu
    simp only [Int.natCast_mul,show ((4:Nat):Int)=4 by decide] at *
    omega
  have l := bounds U x p rx
  rw [h] at l
  have r := bounds V y q ry
  have a := Int.mul_le_mul_of_nonneg_left l.1 (Int.le_of_lt q)
  have b := Int.mul_le_mul_of_nonneg_left l.2 (Int.le_of_lt q)
  have c := Int.mul_le_mul_of_nonneg_left r.1 (Int.le_of_lt p)
  have d := Int.mul_le_mul_of_nonneg_left r.2 (Int.le_of_lt p)
  simp only [Int.mul_add,Int.mul_left_comm V U,Int.mul_comm V U] at a b c d
  simp only [near,Int.mul_sub,Int.mul_left_comm (4*(k:Int)) V,Int.mul_left_comm (4*(k:Int)) U]
  omega

#print axioms closeCell
#print axioms sameDigit
end Latch.Analysis
