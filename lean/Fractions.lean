import Equation413
import Equation401
namespace Latch

-- A number in [0,1] represented at every positive denominator m by
-- overlapping intervals [digit m / m, (digit m + 1) / m].
structure Fraction where
  digit : Nat → Nat
  bound : ∀ m, digit m ≤ m
  coherent : ∀ m n, 0 < m → 0 < n → digit m*n ≤ (digit n+1)*m

namespace Fraction

def rational (a b : Nat) (h : a ≤ b) (p : 0 < b) : Fraction where
  digit := fun m => a*m/b
  bound := by
    intro m
    apply Nat.le_of_mul_le_mul_right _ p
    rw [Nat.mul_comm m b]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right _ h)
  coherent := by
    intro m n _ _
    have l := Nat.div_mul_le_self (a*m) b
    have r : a*n ≤ (a*n/b+1)*b := by
      have := Nat.mod_add_div (a*n) b
      have := Nat.mod_lt (a*n) p
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a*n/b)]
      omega
    apply Nat.le_of_mul_le_mul_right _ p
    rw [Nat.mul_right_comm _ n b,Nat.mul_right_comm _ m b]
    exact Nat.le_trans (Nat.mul_le_mul_right n l)
      (by rw [Nat.mul_right_comm a]; exact Nat.mul_le_mul_right m r)

def zero := rational 0 1 (by decide) (by decide)
def one := rational 1 1 (by decide) (by decide)
def half := rational 1 2 (by decide) (by decide)

def offset (x : Fraction) (m : Int) : Int := x.digit m.toNat

theorem bounds (x : Fraction) {m : Int} (h : 0 ≤ m) : 0 ≤ x.offset m ∧ x.offset m ≤ m := by
  have := x.bound m.toNat
  unfold offset; omega

theorem halfEven (m : Int) (h : 0 ≤ m) : half.offset (2*m) = m := by
  simp [offset,half,rational]
  omega

theorem accuracy (x : Fraction) (k m n : Nat) (p : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    k*(x.digit m*n) ≤ k*(x.digit n*m)+m*n := by
  have h := Nat.mul_le_mul_left k (x.coherent m n (by omega) (by omega))
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add] at h
  have e := Nat.mul_le_mul_left m hn
  rw [Nat.mul_comm m k] at e
  omega

end Fraction

-- First index false is x, true is z. The first pair supplies the boost
-- thresholds and the second pair the restore thresholds.
structure Four where
  a : Bool → Fraction
  b : Bool → Fraction

structure Six where
  first : Bool → Fraction
  second : Bool → Fraction
  third : Bool → Fraction

def Six.offsets (s : Six) (m : Nat) : Links :=
  fun i => ⟨(s.first i).digit m,(s.second i).digit m,(s.third i).digit m⟩

theorem Six.within (s : Six) (m : Nat) (i : Bool) : (s.offsets m i).within m :=
  ⟨(s.first i).bound m,(s.second i).bound m,(s.third i).bound m⟩

def full {p : Setup} (q : Grid p) (θ : Four) : Parameters q.U 380 320 where
  a := fun i => 32000000000*q.B+(θ.a i).offset (6000000000*q.B)
  b := fun i => 32000000000*q.B+(θ.b i).offset (6000000000*q.B)
  drive := by
    intro i
    have := (θ.a i).bounds (m := 6000000000*q.B) (by have := q.bp; omega)
    unfold interval Grid.U V; omega
  restore := by
    intro i
    have := (θ.b i).bounds (m := 6000000000*q.B) (by have := q.bp; omega)
    unfold interval Grid.U V; omega

def narrow {p : Setup} (q : Grid p) (θ : Four) : Parameters q.U 321 379 where
  a := fun i => 32000000000*q.B+(θ.a i).offset (100000000*q.B)
  b := fun i => 37900000000*q.B+(θ.b i).offset (100000000*q.B)
  drive := by
    intro i
    have := (θ.a i).bounds (m := 100000000*q.B) (by have := q.bp; omega)
    unfold interval Grid.U V; omega
  restore := by
    intro i
    have := (θ.b i).bounds (m := 100000000*q.B) (by have := q.bp; omega)
    unfold interval Grid.U V; omega

#print axioms Fraction.rational
#print axioms Fraction.accuracy
#print axioms full
#print axioms narrow
end Latch
