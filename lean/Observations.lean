import Compact
import Integral
namespace Latch

-- (time numerator, denominator, precision, coordinate)
abbrev Query := Nat × Nat × Nat × Bool

def pair (a b : Nat) := (a+b)*(a+b)+a
theorem injectPair {a b c d : Nat} (e : pair a b = pair c d) : a = c ∧ b = d := by
  have lt (x y z w : Nat) (h : x+y < z+w) : pair x y < pair z w := by
    have := Nat.mul_le_mul h h
    simp only [Nat.succ_mul,Nat.mul_succ] at this
    unfold pair
    omega
  have h : a+b = c+d := by
    have k := lt a b c d
    have l := lt c d a b
    omega
  unfold pair at e
  rw [h] at e
  omega

def code (q : Query) := pair q.1 (pair q.2.1 (pair q.2.2.1 q.2.2.2.toNat))

theorem injectCode {x y : Query} (e : code x = code y) : x = y := by
  obtain ⟨a,b,c,i⟩ := x
  obtain ⟨d,f,g,j⟩ := y
  obtain ⟨r,h⟩ := injectPair e
  obtain ⟨s,h⟩ := injectPair h
  obtain ⟨t,u⟩ := injectPair h
  dsimp only at *
  cases i <;> cases j <;> simp_all

noncomputable def decode (k : Nat) : Query := by
  classical
  exact if h : ∃ q, code q = k then Classical.choose h else (0,1,1,false)

theorem decodeCode (q : Query) : decode (code q) = q := by
  have h : ∃ r, code r = code q := ⟨q,rfl⟩
  unfold decode
  rw [dif_pos h]
  exact injectCode (Classical.choose_spec h)

variable {p : Setup} {q : Grid p}

def digit (U x : Int) (k : Nat) := (((k:Int)*x)/U).toNat
theorem digitBound (U x : Int) (k : Nat) (pos : 0 < U) (h : x ≤ 2*U) :
    digit U x k ≤ 2*k := by
  have r := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (k:Int) by omega)
  have t : (k:Int)*x/U < 2*(k:Int)+1 := by
    rw [Int.ediv_lt_iff_lt_mul pos,Int.add_mul,Int.one_mul,Int.mul_assoc]
    rw [Int.mul_left_comm] at r
    omega
  unfold digit; omega

def index (q : Grid p) (a b : Nat) := a*p.m*q.T/b

def observe (r : Input q) (v : Query) :=
  digit q.U (r.solution (index q v.1 v.2.1) v.2.2.2) v.2.2.1

theorem compact {g : Nat → Grid p} (r : ∀ n, Input (g n)) :
    ∃ u : Nat → Nat, (∀ n, n ≤ u n) ∧ ∀ v : Query, ∃ N,
      ∀ n m, N ≤ n → N ≤ m → observe (r (u n)) v = observe (r (u m)) v := by
  let f := fun j n => observe (r n) (decode j)
  let b := fun j => 2*(decode j).2.2.1
  have hb : ∀ j n, f j n ≤ b j := by
    intro j n
    apply digitBound _ _ _ (g n).up
    let v := decode j
    have := (r n).range (index (g n) v.1 v.2.1) v.2.2.2
    have := (r n).bound (index (g n) v.1 v.2.1) v.2.2.2
    unfold v at *
    omega
  obtain ⟨u,hu,h⟩ := diagonal f b hb
  refine ⟨u,hu,fun v => ⟨code v+1,fun n m hn hm => ?_⟩⟩
  simpa only [f,decodeCode] using h (code v) n m hn hm

#print axioms digitBound
#print axioms compact
end Latch
