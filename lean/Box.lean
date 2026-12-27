import Drives
namespace Latch

def sameStart (a : Nat) : Triple := ⟨a,a,a⟩
def earliest (i : Bool) := if i then 19*320-8 else 16*320-8
def early : Links := fun i => sameStart (earliest i)
def launches (r : Links) (T : Nat) : Links := fun i => (r i).shift (earliest i*T)

theorem matchesEarly : Matches jitter early := by
  intro k i
  cases i <;> simp [jitter,coord,coefficient,early,earliest,sameStart,Triple.rate,width] <;> omega

theorem shifted (q : Grid jitter) (r : Links) (t : Nat) (i : Bool) :
    supply q (launches r q.T) t i ≤ supply q (expand early q.T) t i := by
  let a := earliest i*q.T
  let L := width i*jitter.m*q.T
  have x := rampDelay a L t (r i).x
  have y := rampDelay a L t (r i).y
  have z := rampDelay a L t (r i).z
  have u : ((launches r q.T) i).sum L t ≤ (expand early q.T i).sum L t := by
    change ramp (a+(r i).x) L t+ramp (a+(r i).y) L t+ramp (a+(r i).z) L t ≤
      ramp a L t+ramp a L t+ramp a L t
    omega
  exact Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_left u (by cases i <;> decide)) (by decide)

theorem delays (r : Triple) {T k n : Nat} (hn : n < T) (hr : r.within (16*T))
    (a L : Nat) :
    ((sameStart a).scale T).sum (L*T) (k*T+n) - (r.shift (a*T)).sum (L*T) (k*T+n) ≤
      3*((16*T:Nat)*active k a (a+L+16)) := by
  have := delayGap (k := k) a L 16 hn hr.1
  have := delayGap (k := k) a L 16 hn hr.2.1
  have := delayGap (k := k) a L 16 hn hr.2.2
  simp only [sameStart,Triple.shift,Triple.scale,Triple.sum]
  omega

theorem roundedGap (q : Grid jitter) (h : q.H = 240000*V*jitter.m)
    (k : Nat) (i : Bool) :
    coefficient i * (3*((16*q.T:Nat)*active k (earliest i) (earliest i+width i*jitter.m+16))) *
      (V*V) ≤ q.B*coord (jitter.forcing k).2 i := by
  unfold Grid.B
  rw [h]
  cases i
  · change 4130*(3*((16*q.T:Nat)*active k 5112 8968))*(V*V) ≤
      240000*V*320*(q.T:Int)*(3*86041667*active k 5112 8968)
    unfold active
    split <;> simp [V] <;> omega
  · change 24780*(3*((16*q.T:Nat)*active k 6072 6728))*(V*V) ≤
      240000*V*320*(q.T:Int)*(3*516250000*active k 6072 6728)
    unfold active
    split <;> simp [V] <;> omega

theorem injectionGap (q : Grid jitter) (h : q.H = 240000*V*jitter.m)
    (r : Links) (hr : ∀ i, (r i).within (16*q.T)) (k n : Nat) (hn : n < q.T) (i : Bool) :
    supply q (expand early q.T) (k*q.T+n) i - supply q (launches r q.T) (k*q.T+n) i ≤
      q.B*coord (jitter.forcing k).2 i := by
  refine Int.le_trans ?_ (roundedGap q h k i)
  unfold supply
  rw [← Int.sub_mul,← Int.mul_sub]
  refine Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left ?_
    (show 0 ≤ coefficient i by cases i <;> decide)) (by decide)
  exact delays (k := k) (r i) hn (hr i) (earliest i) (width i*jitter.m)

def jitterGrid (T : Nat) (ht : 0 < T) := mesh jitter T ht (by decide) rfl rfl

def inBox (T : Nat) (ht : 0 < T) (θ : Thresholds (jitterGrid T ht))
    (r : Links) (hr : ∀ i, (r i).within (16*T)) : Input (jitterGrid T ht) :=
  fromRamps θ rfl early (launches r T) matchesEarly (shifted _ r) (injectionGap _ rfl r hr)

#print axioms matchesEarly
#print axioms roundedGap
#print axioms injectionGap
#print axioms inBox
end Latch
