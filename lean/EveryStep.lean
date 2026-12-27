import Read
import Observations
namespace Latch
variable {p : Setup} {q : Grid p}

theorem constantStep (x : Motion q) {k : Nat} {u : Pair}
    (ok : step p k u u = true) (b : x.bound k u) {n : Nat} (hn : n < q.T) (i : Bool) :
    sense p.upper (x.D (k*q.T+n) i) (q.B*coord u i) := by
  have e (a : Int) (j : Nat) : line q a a j = q.B*a := by simp [line]
  induction n generalizing i with
  | zero => exact b i
  | succ n ih =>
    have start (j : Bool) : sense p.upper (x.D (k*q.T+n) j) (line q (coord u j) (coord u j) n) := by
      rw [e]; exact ih (by omega) j
    have s := substep x ok (Nat.lt_of_succ_lt hn) start i
    rw [e] at s
    exact s

theorem holdAt (m : Nat) (hm : m < 64) {q : Grid (vertex m 5)} (x : Motion q)
    (t : Nat) (ht : 220*q.T ≤ t) (i : Bool) : 5*x.d t i ≤ q.U := by
  let k := t/q.T
  let n := t%q.T
  have hn : n < q.T := Nat.mod_lt _ q.tp
  have eq : t = k*q.T+n := by rw [Nat.add_comm,Nat.mul_comm k]; exact (Nat.mod_add_div t q.T).symm
  have hk : 220 ≤ k := (Nat.le_div_iff_mul_le q.tp).mpr ht
  have b : x.bound k low := by
    intro j
    have gap := x.gap k 0 q.tp j
    change x.D (k*q.T) j = x.d (k*q.T) j at gap
    rw [gap]
    cases j <;> exact retain m hm x k hk _
  have z := constantStep x (holdLine m k hk) b hn i
  rw [← eq] at z
  have l : x.D t i ≤ q.B*(V/5) := by cases i <;> exact z
  have := (x.valid t i).2.2
  simp [Grid.U,V] at l ⊢
  omega

theorem flipAt {q : Grid jitter} (x : Motion q) (t : Nat)
    (ht : 27528*q.T ≤ t) (i : Bool) : 4*q.U ≤ 5*x.d t i := by
  let k := t/q.T
  let n := t%q.T
  have hn : n < q.T := Nat.mod_lt _ q.tp
  have eq : t = k*q.T+n := by rw [Nat.add_comm,Nat.mul_comm k]; exact (Nat.mod_add_div t q.T).symm
  have hk : 27528 ≤ k := (Nat.le_div_iff_mul_le q.tp).mpr ht
  have b : x.bound k high := by
    intro j
    have g := Int.le_trans (invert checkedJitter x k hk j) (x.valid _ j).2.2
    cases j <;> exact g
  have z := constantStep x (flipLine k hk) b hn i
  have d := x.gap k n hn i
  change x.D (k*q.T+n) i - x.d (k*q.T+n) i ≤ q.B*coord (jitter.forcing k).2 i at d
  rw [quietBox k hk,← eq] at d
  rw [← eq] at z
  have l : q.B*(4*V/5) ≤ x.D t i := by cases i <;> exact z
  simp [Grid.U,V] at l ⊢
  cases i <;> simp [coord] at d <;> omega

#print axioms constantStep
#print axioms holdAt
#print axioms flipAt
end Latch
