import Slab
namespace Latch
variable {p : Setup} {q : Grid p}

structure Input (q : Grid p) where
  a : Bool → Int
  b : Bool → Int
  A : Nat → Bool → Int
  E : Nat → Bool → Int
  boost : ∀ i, 0 ≤ a i ∧ sense p.upper (q.B*coord p.boost i) (a i)
  restore : ∀ i, 0 ≤ b i ∧ sense p.upper (b i) (q.B*coord p.restore i)
  zero : ∀ i, A 0 i = 0 ∧ E 0 i = 0
  mono : ∀ t i, A t i ≤ A (t+1) i
  bound : ∀ t i, A t i ≤ q.U
  early : ∀ t i, A t i ≤ E t i
  gap : ∀ k n, n < q.T → ∀ i, let t := k*q.T+n
    if p.upper then E t i = A t i else E t i - A t i ≤ q.B*coord (p.forcing k).2 i
  rate : ∀ k n, n < q.T → ∀ i, let t := k*q.T+n
    q.W*(E (t+1) i - E t i) = coord (p.forcing k).1 i*q.U*q.U

namespace Input
variable (r : Input q)

def charge (i : Bool) (d g : Int) :=
  q.W*d + 1200*field i q.U (r.a i) (r.b i) d g

theorem envelope (i : Bool) {d g s : Int} (dx : 0 ≤ d) (gx : 0 ≤ g)
    (dg : g ≤ 2*q.U) (lo : 0 ≤ s) (top : s ≤ q.U) (ds : d ≤ q.U+s) :
    0 ≤ r.charge i d g / q.W ∧ r.charge i d g / q.W ≤ q.U+s := by
  have ha := (r.boost i).1
  have hb := (r.restore i).1
  have ⟨l,h⟩ := rails i (r.a i) (r.b i) g (Int.le_of_lt q.up)
  have low := updatedMono i ha hb gx dg (Int.le_refl 0) dx (by omega) q.fineW
  rw [Int.mul_zero] at low
  unfold charge
  refine ⟨Int.ediv_nonneg (by omega) (Int.le_of_lt q.wp),?_⟩
  have goal : q.W*d + 1200*field i q.U (r.a i) (r.b i) d g ≤ q.W*(q.U+s) := by
    by_cases a : d ≤ q.U
    · have := updatedMono i ha hb gx dg dx a (by omega) q.fineW
      have := Int.mul_le_mul_of_nonneg_left (show q.U ≤ q.U+s by omega) (Int.le_of_lt q.wp)
      omega
    have := ownMono i q.U (r.a i) (r.b i) g (show q.U ≤ d by omega)
    have := Int.mul_le_mul_of_nonneg_left ds (Int.le_of_lt q.wp)
    omega
  have z := Int.emod_add_ediv (q.W*d + 1200*field i q.U (r.a i) (r.b i) d g) q.W
  have := Int.emod_nonneg (q.W*d + 1200*field i q.U (r.a i) (r.b i) d g) (Int.ne_of_gt q.wp)
  exact Int.le_of_mul_le_mul_left (by omega) q.wp

def euler : Nat → Bool → Int
  | 0, _ => 0
  | t+1, i => r.charge i (euler t i) (euler t (!i)) / q.W + (r.A (t+1) i - r.A t i)

theorem limits (t : Nat) (i : Bool) :
    0 ≤ r.A t i ∧ 0 ≤ r.euler t i ∧ r.euler t i ≤ q.U+r.A t i := by
  induction t generalizing i with
  | zero => rw [euler,(r.zero i).1]; have := q.up; omega
  | succ t ih =>
    have z := ih i
    have g := ih (!i)
    have := r.bound t (!i)
    have := r.envelope i z.2.1 g.2.1 (by omega) z.1 (r.bound t i) z.2.2
    have := r.mono t i
    rw [euler]
    omega

def D (t : Nat) (i : Bool) := r.euler t i + r.E t i - r.A t i

theorem residual (small : q.W ≤ q.B*q.B) (k n : Nat) (hn : n < q.T) (i : Bool) :
    let t := k*q.T+n
    sense p.upper (q.W*(r.D (t+1) i-r.D t i))
      (1200*field i q.U (r.a i) (r.b i) (r.euler t i) (r.euler t (!i)) +
        (coord (p.forcing k).1 i*q.U*q.U + dir p*(q.B*q.B))) := by
  intro t
  let f := r.charge i (r.euler t i) (r.euler t (!i))
  have e : r.D (t+1) i-r.D t i = f/q.W - r.euler t i + (r.E (t+1) i-r.E t i) := by
    unfold D f
    rw [euler]
    omega
  have h := Int.emod_add_ediv f q.W
  have h₁ := Int.emod_nonneg f (Int.ne_of_gt q.wp)
  have h₂ := Int.emod_lt_of_pos f q.wp
  rw [e,Int.mul_add,Int.mul_sub,r.rate k n hn i]
  have a : f = q.W*r.euler t i +
      1200*field i q.U (r.a i) (r.b i) (r.euler t i) (r.euler t (!i)) := rfl
  cases v : p.upper <;> simp [sense,dir,v] <;> omega

def run (small : q.W ≤ q.B*q.B) : Motion q where
  a := r.a
  b := r.b
  d := r.euler
  D := r.D
  initial := by intro i; simp [D,euler,(r.zero i).1,(r.zero i).2]
  valid := by
    intro t i
    have := r.limits t i
    have := r.bound t i
    have := r.early t i
    unfold D
    omega
  boost := r.boost
  restore := r.restore
  gap := by
    intro k n hn i
    have a := r.gap k n hn i
    cases h : p.upper <;> simp [D,h] at a ⊢ <;> omega
  law := r.residual small

#print axioms envelope
#print axioms limits
#print axioms residual
#print axioms run
end Input
end Latch
