import Euler
namespace Latch
variable {p : Setup}

-- T subdivisions of each certificate step. The voltage unit makes one
-- microstep of input exactly rate times V squared.
def mesh (p : Setup) (T : Nat) (ht : 0 < T) (hm : 3 ≤ p.m)
    (hl : p.load = 10) (hs : p.strength = 10) : Grid p where
  H := 240000*V*p.m
  T := T
  hp := Int.mul_pos (by decide) (by omega)
  tp := ht
  load := hl
  strength := hs
  fine := Nat.le_trans hm (Nat.le_mul_of_pos_right p.m ht)

theorem precision (q : Grid p) (h : q.H = 240000*V*p.m) : q.W = q.B*q.B := by
  unfold Grid.W speed Grid.B
  rw [h]
  ac_rfl

theorem scaleRate (q : Grid p) (h : q.H = 240000*V*p.m)
    {r e : Int} (eq : e = r*(V*V)) : q.W*e = r*q.U*q.U := by
  rw [precision q h,eq]
  unfold Grid.U
  ac_rfl

def ramp (a L t : Nat) : Int := (min (t-a) L : Nat)
theorem rampBounds (a L t : Nat) :
    0 ≤ ramp a L t ∧ ramp a L t ≤ L ∧ ramp a L t ≤ ramp a L (t+1) := by
  unfold ramp; omega

theorem onGrid {T k n : Nat} (hn : n < T) (a : Nat) :
    a*T ≤ k*T+n ↔ a ≤ k := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro ha
    have := Nat.mul_le_mul_right T (show k+1 ≤ a by omega)
    rw [Nat.succ_mul] at this
    omega
  · intro h
    have := Nat.mul_le_mul_right T h
    omega

theorem rampNext (a L : Nat) {T k n : Nat} (hn : n < T) :
    ramp (a*T) (L*T) (k*T+n+1) - ramp (a*T) (L*T) (k*T+n) = active k a (a+L) := by
  have h := onGrid (k := k) hn a
  have b := onGrid (k := k) hn (a+L)
  rw [Nat.add_mul] at b
  unfold ramp active
  split
  · rename_i on
    simp only [Bool.and_eq_true,decide_eq_true_eq] at on
    have := h.mpr on.1
    have t : k*T+n < a*T+L*T := Nat.lt_of_not_le (fun e => Nat.not_le_of_gt on.2 (b.mp e))
    omega
  · rename_i off
    simp only [Bool.and_eq_true,decide_eq_true_eq] at off
    omega

theorem rampDelay (a L t r : Nat) :
    0 ≤ ramp a L t - ramp (a+r) L t ∧ ramp a L t - ramp (a+r) L t ≤ r := by
  unfold ramp; omega

theorem delayGap (a L d : Nat) {T k n r : Nat} (hn : n < T) (hr : r ≤ d*T) :
    ramp (a*T) (L*T) (k*T+n) - ramp (a*T+r) (L*T) (k*T+n) ≤
      (d*T:Nat)*active k a (a+L+d) := by
  have h := onGrid (k := k) hn a
  have b := onGrid (k := k) hn (a+L+d)
  rw [Nat.add_mul,Nat.add_mul] at b
  unfold active
  split
  · rw [Int.mul_one]
    have := rampDelay (a*T) (L*T) (k*T+n) r
    omega
  · rename_i no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at no
    rw [Int.mul_zero]
    unfold ramp
    omega

-- Three independent launches on one side.
structure Triple where
  x : Nat
  y : Nat
  z : Nat

def Triple.sum (a : Triple) (L t : Nat) :=
  ramp a.x L t + ramp a.y L t + ramp a.z L t

theorem Triple.bounds (a : Triple) (L t : Nat) :
    a.sum L 0 = 0 ∧ a.sum L t ≤ 3*(L:Int) ∧ a.sum L t ≤ a.sum L (t+1) := by
  have := rampBounds a.x L t
  have := rampBounds a.y L t
  have := rampBounds a.z L t
  unfold sum
  constructor
  · simp [ramp]
  omega

def Triple.scale (a : Triple) (T : Nat) : Triple := ⟨a.x*T,a.y*T,a.z*T⟩
def Triple.shift (r : Triple) (a : Nat) : Triple := ⟨a+r.x,a+r.y,a+r.z⟩
def Triple.within (r : Triple) (b : Nat) := r.x ≤ b ∧ r.y ≤ b ∧ r.z ≤ b
def Triple.rate (a : Triple) (L k : Nat) :=
  active k a.x (a.x+L) + active k a.y (a.y+L) + active k a.z (a.z+L)

theorem Triple.rateEq (a : Triple) (L : Nat) {k n T : Nat} (hn : n < T) :
    (a.scale T).sum (L*T) (k*T+n+1) - (a.scale T).sum (L*T) (k*T+n) = a.rate L k := by
  have := rampNext (k := k) a.x L hn
  have := rampNext (k := k) a.y L hn
  have := rampNext (k := k) a.z L hn
  unfold scale rate sum
  dsimp only
  omega

#print axioms precision
#print axioms rampNext
#print axioms delayGap
#print axioms Triple.rateEq
end Latch
