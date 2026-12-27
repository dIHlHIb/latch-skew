import Circuit
namespace Energy
open Latch
namespace Circuit
variable {q : Units} (c : Circuit q)

def s (t : Nat) := c.flow t false + c.flow t true

theorem dissipation (t j : Nat) (hj : j < 9360)
    (lo : (j:Int)*q.w ≤ c.s t) (hi : c.s t ≤ ((j:Int)+1)*q.w) :
    c.s (t+1)-c.s t ≤
      (c.A (t+1) false-c.A t false + (c.A (t+1) true-c.A t true) - 1200*D j*q.C)*q.G := by
  let u := c.A (t+1) false-c.A t false
  let v := c.A (t+1) true-c.A t true
  have h := physicalLoss j hj q.w _ _ _ _ _ _ q.wp (c.range t false).1 (c.range t true).1
    (c.drive false).1 (c.restore false).2 (c.drive true).1 (c.restore true).2 lo hi
  have e : c.current false (c.flow t) + c.current true (c.flow t) ≤ -1200*(D j*(q.w*q.w)) := by
    rw [Int.mul_assoc (-D j),Int.neg_mul] at h
    change field false q.U _ _ _ _ + field true q.U _ _ _ _ ≤ _ at h
    change 1200*field false q.U (c.a false) (c.b false) (c.flow t false) (c.flow t true) +
      1200*field true q.U (c.a true) (c.b true) (c.flow t true) (c.flow t false) ≤ _
    omega
  rw [← q.scale] at e
  have comb := Int.add_le_add (c.truncation t false) (c.truncation t true)
  rw [← Int.mul_add] at comb
  have eq : c.flow (t+1) false-c.flow t false-u*q.G +
      (c.flow (t+1) true-c.flow t true-v*q.G) = c.s (t+1)-c.s t-(u+v)*q.G := by
    unfold s; rw [Int.add_mul]; omega
  rw [eq,Int.mul_sub] at comb
  apply Int.le_of_mul_le_mul_left _ q.positive
  change _ ≤ q.W*((u+v-1200*D j*q.C)*q.G)
  rw [Int.sub_mul,Int.mul_sub q.W ((u+v)*q.G)]
  rw [Int.mul_assoc (1200*D j),Int.mul_assoc 1200,Int.mul_left_comm q.W 1200,Int.mul_left_comm q.W (D j)]
  omega

#print axioms dissipation
end Circuit
end Energy
