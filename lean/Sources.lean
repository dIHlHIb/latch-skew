import Dissipation
import Pulse
namespace Energy
open Latch

def duration (i : Bool) := if i then 2000 else 12000
def factor (i : Bool) : Int := if i then 60*N*N else 10*N*N

def window (F a t : Nat) := a*F ≤ t ∧ t ≤ (a+24000)*F
def insideWindow (F : Nat) (i : Bool) (s : Triple) :=
  let a := if i then 2000 else 0
  window F a s.x ∧ window F (a+4000) s.y ∧ window F (a+8000) s.z

structure Sources (q : Units) where
  a : Bool → Int
  b : Bool → Int
  links : Bool → Cap
  starts : Bool → Triple
  boost : ∀ i, 3200*q.w ≤ a i ∧ a i ≤ 3800*q.w
  restore : ∀ i, 3200*q.w ≤ b i ∧ b i ≤ 3800*q.w
  link : ∀ i, (links i).admissible q.C
  timing : ∀ i, insideWindow q.F i (starts i)

def pulse (c : Cap) (s : Triple) (L t : Nat) : Int :=
  c.x*ramp s.x L t + c.y*ramp s.y L t + c.z*ramp s.z L t

theorem pulseRange (C : Int) (c : Cap) (s : Triple) (L t : Nat) (ok : c.admissible C) :
    0 ≤ pulse c s L t ∧ pulse c s L t ≤ 3*401*C*L ∧
    0 ≤ pulse c s L (t+1)-pulse c s L t ∧ pulse c s L (t+1)-pulse c s L t ≤ 3*401*C := by
  have single (a : Int) (u : Nat) (p : 0 ≤ a) (h : a ≤ 401*C) :
      0 ≤ a*ramp u L t ∧ a*ramp u L t ≤ 401*C*L ∧
      0 ≤ a*ramp u L (t+1)-a*ramp u L t ∧ a*ramp u L (t+1)-a*ramp u L t ≤ 401*C := by
    have e := rampBounds u L t
    have f := Int.mul_le_mul_of_nonneg_left e.2.2 p
    have g := Int.mul_le_mul_of_nonneg_left
      (show ramp u L (t+1) ≤ ramp u L t+1 by unfold ramp; omega) p
    rw [Int.mul_add,Int.mul_one] at g
    exact ⟨Int.mul_nonneg p e.1,Int.mul_le_mul h e.2.1 e.1 (by omega),by omega,by omega⟩
  obtain ⟨x,y,u,v,f,g⟩ := ok
  have := single _ s.x x y
  have := single _ s.y u v
  have := single _ s.z f g
  unfold pulse
  rw [Int.mul_assoc 3 401,Int.mul_assoc 3]
  omega

variable {q : Units}

namespace Sources
variable (s : Sources q)

def charge (t : Nat) (i : Bool) :=
  factor i * pulse (s.links i) (s.starts i) (duration i*q.F) t

theorem supply (t : Nat) (i : Bool) :
    0 ≤ s.charge t i ∧ s.charge t i ≤ q.cap ∧ 0 ≤ s.charge (t+1) i-s.charge t i ∧
      s.charge (t+1) i-s.charge t i ≤ (if i then fast else slow)*q.C := by
  have h := pulseRange _ _ (s.starts i) (duration i*q.F) t (s.link i)
  have f : 0 ≤ factor i := by cases i <;> decide
  have a := Int.mul_le_mul_of_nonneg_left h.2.1 f
  have b := Int.mul_le_mul_of_nonneg_left h.2.2.2 f
  have c := Int.mul_nonneg f h.2.2.1
  unfold charge
  rw [← Int.mul_sub]
  refine ⟨Int.mul_nonneg f h.1,Int.le_trans a ?_,c,Int.le_trans b ?_⟩
  · cases i <;> simp [factor,duration,Units.cap,N,Int.mul_assoc]
    all_goals
      rw [Int.mul_left_comm q.C 1000]
      first | rw [Int.mul_left_comm q.C 12000] | rw [Int.mul_left_comm q.C 2000]
      omega
  cases i <;> simp [factor,slow,fast,N,Int.mul_assoc] <;> omega

theorem quiet (t : Nat) (h : q.stop ≤ t) (i : Bool) : s.charge (t+1) i = s.charge t i := by
  let L := duration i*q.F
  have w := s.timing i
  have a : (s.starts i).x+L ≤ t ∧ (s.starts i).y+L ≤ t ∧ (s.starts i).z+L ≤ t := by
    unfold Units.stop at h
    unfold L
    cases i <;> simp [insideWindow,window,duration] at w ⊢ <;> omega
  have e (x : Nat) (b : x+L ≤ t) : ramp x L (t+1) = ramp x L t := by unfold ramp; omega
  unfold charge pulse
  rw [e _ a.1,e _ a.2.1,e _ a.2.2]

def circuit : Circuit q where
  a := s.a
  b := s.b
  A := s.charge
  start := by intro i; simp [charge,pulse,ramp]
  drive := s.boost
  restore := s.restore
  total := fun t i => ⟨(s.supply t i).1,Int.le_trans
    (Int.mul_le_mul_of_nonneg_right (s.supply t i).2.1 (Int.le_of_lt q.gp)) q.smallCap⟩
  rate := fun t i => (s.supply t i).2.2.1
  quiet := s.quiet

def path : Path q where
  s := s.circuit.s
  A := fun t => s.circuit.A t false
  B := fun t => s.circuit.A t true
  start := rfl
  nonneg := fun t => Int.add_nonneg (s.circuit.range t false).1 (s.circuit.range t true).1
  rise := fun t => ⟨(s.supply t false).1,(s.supply t false).2.1⟩
  fall := fun t => ⟨(s.supply t true).1,(s.supply t true).2.1⟩
  u := fun t => (s.supply t false).2.2
  v := fun t => (s.supply t true).2.2
  off := fun t h => ⟨s.circuit.quiet t h false,s.circuit.quiet t h true⟩
  law := s.circuit.dissipation

theorem holds (t : Nat) (ht : 88651*q.F ≤ t) (i : Bool) :
    0 ≤ s.circuit.flow t i ∧ 5*s.circuit.flow t i ≤ q.U := by
  have b : s.circuit.flow t false+s.circuit.flow t true ≤ 2000*q.w := path401 s.path t ht
  have := (s.circuit.range t true).1
  have := (s.circuit.range t false).1
  unfold Units.U N
  cases i <;> omega

#print axioms holds
#print axioms pulseRange
#print axioms supply
#print axioms quiet
#print axioms circuit
end Sources
end Energy
