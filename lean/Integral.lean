import Euler
namespace Latch
namespace Input
variable {p : Setup} {q : Grid p} (r : Input q)

-- Accumulate the unrounded cell increments. The discarded fraction is
-- carried to the next step. Input is cumulative and kept separate.
def force (x : Bool → Int) (i : Bool) :=
  1200*field i q.U (r.a i) (r.b i) (x i) (x (!i))

def physical (t : Nat) (y : Bool → Int) (i : Bool) := y i / q.W + r.A t i

def primitive : Nat → Bool → Int
  | 0, _ => 0
  | t+1, i => primitive t i + r.force (r.physical t (primitive t)) i

def solution (t : Nat) := r.physical t (r.primitive t)

theorem discrepancy (t : Nat) (i : Bool) :
    0 ≤ r.primitive t i - q.W*(r.solution t i-r.A t i) ∧
    r.primitive t i - q.W*(r.solution t i-r.A t i) < q.W := by
  have := Int.emod_add_ediv (r.primitive t i) q.W
  have := Int.emod_nonneg (r.primitive t i) (Int.ne_of_gt q.wp)
  have := Int.emod_lt_of_pos (r.primitive t i) q.wp
  unfold solution physical
  rw [Int.add_sub_cancel]
  omega

theorem integral (t : Nat) (i : Bool) :
    (List.range t).foldl (fun y j => y + r.force (r.solution j) i) 0 =
      r.primitive t i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ,List.foldl_append,ih]
    rfl

theorem riemann (t : Nat) (i : Bool) :
    let S := (List.range t).foldl (fun y j => y + r.force (r.solution j) i) 0
    q.W*(r.solution t i-r.A t i) ≤ S ∧ S < q.W*(r.solution t i-r.A t i+1) := by
  dsimp only
  rw [r.integral,Int.mul_add,Int.mul_one]
  have := r.discrepancy t i
  omega

theorem cellRange (i : Bool) {d g s : Int} (dx : 0 ≤ d) (gx : 0 ≤ g)
    (dg : g ≤ 2*q.U) (lo : 0 ≤ s) (top : s ≤ q.U) (ds : d ≤ q.U+s) :
    0 ≤ r.charge i d g ∧ r.charge i d g ≤ q.W*(q.U+s) := by
  have ha := (r.boost i).1
  have hb := (r.restore i).1
  have ⟨l,h⟩ := rails i (r.a i) (r.b i) g (Int.le_of_lt q.up)
  have low := updatedMono i ha hb gx dg (Int.le_refl 0) dx (by omega) q.fineW
  rw [Int.mul_zero] at low
  unfold charge
  refine ⟨by omega,?_⟩
  by_cases a : d ≤ q.U
  · have := updatedMono i ha hb gx dg dx a (by omega) q.fineW
    have := Int.mul_le_mul_of_nonneg_left (show q.U ≤ q.U+s by omega) (Int.le_of_lt q.wp)
    omega
  have := ownMono i q.U (r.a i) (r.b i) g (show q.U ≤ d by omega)
  have := Int.mul_le_mul_of_nonneg_left ds (Int.le_of_lt q.wp)
  omega

theorem range (t : Nat) (i : Bool) :
    0 ≤ r.A t i ∧ 0 ≤ r.solution t i ∧ r.solution t i ≤ q.U+r.A t i := by
  induction t generalizing i with
  | zero =>
    have := q.up
    simp [solution,physical,primitive,(r.zero i).1]
    omega
  | succ t ih =>
    have z := ih i
    have g := ih (!i)
    have := r.bound t (!i)
    have c := r.cellRange i z.2.1 g.2.1 (by omega) z.1 (r.bound t i) z.2.2
    have := r.mono t i
    have e := r.discrepancy t i
    have f := r.discrepancy (t+1) i
    have y : r.primitive (t+1) i = r.primitive t i + r.force (r.solution t) i := rfl
    unfold force at y
    unfold charge at c
    simp only [Int.mul_sub,Int.mul_add] at e f c
    have p := q.wp
    have a := Int.mul_le_mul_of_nonneg_left (r.mono t i) (Int.le_of_lt p)
    refine ⟨by omega,?_,?_⟩
    · apply Classical.byContradiction; intro hn
      have := Int.mul_le_mul_of_nonneg_left (show r.solution (t+1) i ≤ -1 by omega) (Int.le_of_lt p)
      rw [Int.mul_neg,Int.mul_one] at this
      omega
    · apply Classical.byContradiction; intro hn
      have := Int.mul_le_mul_of_nonneg_left
        (show q.U+r.A (t+1) i+1 ≤ r.solution (t+1) i by omega) (Int.le_of_lt p)
      rw [Int.mul_add,Int.mul_add,Int.mul_one] at this
      omega

def corrected (t : Nat) (i : Bool) := r.solution t i + r.E t i - r.A t i

theorem compensatedLaw (small : q.W ≤ q.B*q.B) (k n : Nat) (hn : n < q.T) (i : Bool) :
    let t := k*q.T+n
    sense p.upper (q.W*(r.corrected (t+1) i-r.corrected t i))
      (1200*field i q.U (r.a i) (r.b i) (r.solution t i) (r.solution t (!i)) +
        (coord (p.forcing k).1 i*q.U*q.U + dir p*(q.B*q.B))) := by
  intro t
  have e := r.discrepancy t i
  have f := r.discrepancy (t+1) i
  have y : r.primitive (t+1) i = r.primitive t i + r.force (r.solution t) i := rfl
  have rate : q.W*(r.E (t+1) i-r.E t i) = coord (p.forcing k).1 i*q.U*q.U := r.rate k n hn i
  unfold force at y
  unfold corrected
  simp only [Int.mul_sub,Int.mul_add] at e f rate ⊢
  cases v : p.upper <;> simp [sense,dir,v] <;> omega

def compensated (small : q.W ≤ q.B*q.B) : Motion q where
  a := r.a
  b := r.b
  d := r.solution
  D := r.corrected
  initial := by intro i; simp [corrected,solution,physical,primitive,(r.zero i).1,(r.zero i).2]
  valid := by
    intro t i
    have := r.range t i
    have := r.bound t i
    have := r.early t i
    unfold corrected
    omega
  boost := r.boost
  restore := r.restore
  gap := by
    intro k n hn i
    have a := r.gap k n hn i
    cases h : p.upper <;> simp [corrected,h] at a ⊢ <;> omega
  law := r.compensatedLaw small

#print axioms riemann
#print axioms range
#print axioms compensated
end Input
end Latch
