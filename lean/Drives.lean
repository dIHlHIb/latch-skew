import Pulse
namespace Latch

variable {p : Setup} {q : Grid p}

structure Thresholds (q : Grid p) where
  a : Bool → Int
  b : Bool → Int
  boost : ∀ i, 0 ≤ a i ∧ sense p.upper (q.B*coord p.boost i) (a i)
  restore : ∀ i, 0 ≤ b i ∧ sense p.upper (b i) (q.B*coord p.restore i)

def width (i : Bool) := if i then 2 else 12
def coefficient (i : Bool) : Int := if i then 24780 else 4130
def Links := Bool → Triple

def supply (q : Grid p) (s : Links) (t : Nat) (i : Bool) : Int :=
  coefficient i * (s i).sum (width i * p.m * q.T) t * (V*V)

theorem supplyLimit (q : Grid p) (h : q.H = 240000*V*p.m) (s : Links) (t : Nat) (i : Bool) :
    supply q s 0 i = 0 ∧ supply q s t i ≤ q.U ∧ supply q s t i ≤ supply q s (t+1) i := by
  have z := (s i).bounds (width i * p.m * q.T) t
  have n : 0 ≤ (p.m:Int)*q.T := Int.mul_nonneg (by omega) (by omega)
  have a : q.U = 240000*(V*V)*((p.m:Int)*q.T) := by
    unfold Grid.U Grid.B; rw [h]; ac_rfl
  rw [a]
  unfold supply
  rw [z.1]
  cases i <;> simp [width,coefficient,V,Int.mul_assoc] at z ⊢ <;> omega

def expand (s : Links) (T : Nat) : Links := fun i => (s i).scale T
def Matches (p : Setup) (s : Links) :=
  ∀ k i, coord (p.forcing k).1 i = coefficient i * (s i).rate (width i * p.m) k

theorem rateOf (q : Grid p) (h : q.H = 240000*V*p.m) (s : Links) (e : Matches p s)
    (k n : Nat) (hn : n < q.T) (i : Bool) :
    let t := k*q.T+n
    q.W*(supply q (expand s q.T) (t+1) i - supply q (expand s q.T) t i) =
      coord (p.forcing k).1 i*q.U*q.U := by
  apply scaleRate q h
  unfold supply expand
  rw [← Int.sub_mul,← Int.mul_sub,Triple.rateEq _ _ hn,e]

def fromRamps (θ : Thresholds q) (h : q.H = 240000*V*p.m)
    (s a : Links) (e : Matches p s)
    (order : ∀ t i, supply q a t i ≤ supply q (expand s q.T) t i)
    (gap : ∀ k n, n < q.T → ∀ i, let t := k*q.T+n
      let E := supply q (expand s q.T) t i
      let A := supply q a t i
      if p.upper then E = A else E-A ≤ q.B*coord (p.forcing k).2 i) : Input q where
  a := θ.a
  b := θ.b
  A := supply q a
  E := supply q (expand s q.T)
  boost := θ.boost
  restore := θ.restore
  zero := fun i => ⟨(supplyLimit q h a 0 i).1,(supplyLimit q h (expand s q.T) 0 i).1⟩
  mono := fun t i => (supplyLimit q h a t i).2.2
  bound := fun t i => (supplyLimit q h a t i).2.1
  early := order
  gap := gap
  rate := rateOf q h s e

#print axioms supplyLimit
#print axioms rateOf
#print axioms fromRamps
end Latch
