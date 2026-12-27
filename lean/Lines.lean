import Compare
namespace Latch

structure Grid (p : Setup) where
  H : Int
  T : Nat
  hp : 0 < H
  tp : 0 < T
  load : p.load = 10
  strength : p.strength = 10
  fine : 3 ≤ p.m*T

variable {p : Setup}
def Grid.B (q : Grid p) := q.H*q.T
def Grid.U (q : Grid p) := q.B*V
def Grid.W (q : Grid p) := speed p q.B q.T
theorem Grid.bp (q : Grid p) : 0 < q.B := Int.mul_pos q.hp (by have := q.tp; omega)
theorem Grid.up (q : Grid p) : 0 < q.U := Int.mul_pos q.bp (by decide)
theorem Grid.fineW (q : Grid p) : 705600*q.U ≤ q.W := by
  have f : (3:Int) ≤ p.m*(q.T:Int) := by rw [← Int.natCast_mul]; have := q.fine; omega
  have a := Int.mul_le_mul_of_nonneg_left f (Int.le_of_lt q.up)
  change 705600*q.U ≤ 240000*q.U*p.m*q.T
  have := q.up
  rw [Int.mul_assoc,Int.mul_assoc]
  omega
theorem Grid.wp (q : Grid p) : 0 < q.W := by have := q.fineW; have := q.up; omega

def line (q : Grid p) (u v : Int) (n : Nat) :=
  q.B*u + (n:Int)*(q.H*(v-u))

theorem lineEnds (q : Grid p) (u v : Int) :
    line q u v 0 = q.B*u ∧ line q u v q.T = q.B*v := by
  unfold line
  rw [Int.mul_left_comm (q.T:Int),← Int.mul_assoc q.H,← show q.B=q.H*q.T from rfl,
    Int.mul_sub q.B]
  simp; omega

theorem lineNext (q : Grid p) (u v : Int) (n : Nat) :
    line q u v (n+1)-line q u v n = q.H*(v-u) := by
  unfold line; rw [Int.ofNat_succ,Int.add_mul,Int.one_mul]; omega

theorem lineBounds (q : Grid p) (u v : Int) {n : Nat} (hn : n ≤ q.T) :
    q.B*min u v ≤ line q u v n ∧ line q u v n ≤ q.B*max u v := by
  have ht := (lineEnds q u v).2
  unfold line at *
  have hp := q.hp
  by_cases h : u ≤ v
  · have l := Int.mul_nonneg (show 0 ≤ (n:Int) by omega)
      (Int.mul_nonneg (Int.le_of_lt hp) (show 0 ≤ v-u by omega))
    have r := Int.mul_le_mul_of_nonneg_right (show (n:Int) ≤ q.T by omega)
      (Int.mul_nonneg (Int.le_of_lt hp) (show 0 ≤ v-u by omega))
    rw [Int.min_eq_left h,Int.max_eq_right h]
    omega
  have l := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:Int) by omega)
    (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp) (show v-u ≤ 0 by omega))
  have r := Int.mul_le_mul_of_nonpos_right (show (n:Int) ≤ q.T by omega)
    (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp) (show v-u ≤ 0 by omega))
  rw [Int.min_eq_right (by omega),Int.max_eq_left (by omega)]
  omega

#print axioms Grid.fineW
#print axioms lineBounds
end Latch
