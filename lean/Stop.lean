import Track
import Corners

namespace Latch

def low : Pair := (V/5,V/5)
def high : Pair := (4*V/5,4*V/5)

theorem quietMask (m k : Nat) (hk : 220 ≤ k) :
    (vertex m 5).forcing k = ((0,0),(0,0)) := by
  have z (j a b : Nat) (h : a+b ≤ 20) :
      active k ((a + if m.testBit j then 24 else 0)*5)
        ((a + if m.testBit j then 24 else 0)*5 + b*5) = 0 := by
    unfold active
    split <;> simp <;> omega
  simp only [vertex,z 0 0 12 (by decide),z 1 4 12 (by decide),z 2 8 12 (by decide),
    z 3 2 2 (by decide),z 4 6 2 (by decide),z 5 10 2 (by decide)]
  decide

theorem quietBox (k : Nat) (hk : 27528 ≤ k) :
    jitter.forcing k = ((0,0),(0,0)) := by
  have z (a b : Nat) (h : b ≤ 27528) : active k a b = 0 := by
    simp [active,show ¬ k < b by omega]
  simp [jitter,z (16*320-8) (16*320-8+3840) (by decide),
    z (19*320-8) (19*320-8+640) (by decide),z (16*320-8) (16*320-8+3856) (by decide),
    z (19*320-8) (19*320-8+656) (by decide)]

def silent (p : Setup) : Setup := {p with forcing := fun _ => ((0,0),(0,0))}
theorem still (p : Setup) (k : Nat) (u : Pair) (h : p.forcing k = ((0,0),(0,0))) :
    step p k u u = step (silent p) 0 u u := by
  simp only [step,legal,dir,unit,slack,rhs,h,silent]

theorem holdLine (m k : Nat) (hk : 220 ≤ k) : step (vertex m 5) k low low = true := by
  rw [still _ _ _ (quietMask m k hk)]
  change step (silent (vertex 0 5)) 0 low low = true
  decide +kernel

theorem flipLine (k : Nat) (hk : 27528 ≤ k) : step jitter k high high = true := by
  rw [still _ _ _ (quietBox k hk)]
  decide +kernel

theorem retain (m : Nat) (hm : m < 64) {q : Grid (vertex m 5)}
    (x : Motion q) (k : Nat) (hk : 220 ≤ k) (i : Bool) :
    x.d (k*q.T) i ≤ q.B*(V/5) := by
  obtain ⟨w,b,y⟩ := reach x (allMasks m hm)
  have start : x.bound 220 low := by
    intro j
    apply Int.le_trans (b j)
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt q.bp)
    simp only [holds,Bool.and_eq_true,decide_eq_true_eq] at y
    cases j
    · exact y.1
    · exact y.2
  have h := trap x start (holdLine m) k hk i
  have d := (x.valid (k*q.T) i).2.2
  cases i <;> exact Int.le_trans d h

theorem invert (ok : check jitter 27528 flips = true)
    {q : Grid jitter} (x : Motion q) (k : Nat) (hk : 27528 ≤ k) (i : Bool) :
    q.B*(4*V/5) ≤ x.d (k*q.T) i := by
  obtain ⟨w,b,y⟩ := reach x ok
  have start : x.bound 27528 high := by
    intro j
    refine Int.le_trans ?_ (b j)
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt q.bp)
    simp only [flips,Bool.and_eq_true,decide_eq_true_eq] at y
    cases j
    · exact y.1
    · exact y.2
  have h := trap x start flipLine k hk i
  have d := x.gap k 0 q.tp i
  change x.D (k*q.T) i - x.d (k*q.T) i ≤ q.B*coord (jitter.forcing k).2 i at d
  rw [quietBox k hk] at d
  have a : q.B*(4*V/5) ≤ x.D (k*q.T) i := by cases i <;> exact h
  cases i <;> simp [coord] at d <;> omega

#print axioms holdLine
#print axioms flipLine
#print axioms retain
#print axioms invert
end Latch
