import EveryStep
namespace Latch

variable {p : Setup} {g : Nat → Grid p}

-- Integer observations at all rational times. An observation j at
-- precision k locates the voltage in [j/k,(j+1)/k].
def Limit (r : ∀ n, Input (g n)) (v : Query → Nat) :=
  ∃ u : Nat → Nat, (∀ n, n ≤ u n) ∧
    ∀ a : Query, ∃ N, ∀ n, N ≤ n → observe (r (u n)) a = v a

theorem limitExists (r : ∀ n, Input (g n)) : ∃ v, Limit r v := by
  obtain ⟨u,hu,h⟩ := compact r
  let t := fun a => Classical.choose (h a)
  refine ⟨fun a => observe (r (u (t a))) a,u,hu,fun a => ⟨t a,?_⟩⟩
  intro n hn
  exact Classical.choose_spec (h a) n (t a) hn (Nat.le_refl _)

theorem lowDigit {U x : Int} (k : Nat) (pu : 0 < U) (h : 5*x ≤ U) :
    5*digit U x k ≤ k := by
  have l := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (k:Int) by omega)
  rw [Int.mul_left_comm] at l
  have y := Int.emod_add_ediv ((k:Int)*x) U
  have z := Int.emod_nonneg ((k:Int)*x) (Int.ne_of_gt pu)
  have t : 5*((k:Int)*x/U) ≤ (k:Int) := by
    apply Int.le_of_mul_le_mul_left _ pu
    rw [Int.mul_left_comm U,Int.mul_comm U (k:Int)]
    omega
  unfold digit
  omega

theorem highDigit {U x : Int} (k : Nat) (pu : 0 < U) (h : 4*U ≤ 5*x) :
    4*k ≤ 5*(digit U x k+1) := by
  have l := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (k:Int) by omega)
  rw [Int.mul_left_comm,Int.mul_left_comm (k:Int) 5] at l
  have := Int.emod_add_ediv ((k:Int)*x) U
  have := Int.emod_lt_of_pos ((k:Int)*x) pu
  have t : 4*(k:Int) ≤ 5*((k:Int)*x/U+1) := by
    apply Int.le_of_mul_le_mul_left _ pu
    rw [Int.mul_left_comm U,Int.mul_comm U (k:Int),Int.mul_left_comm U 5,Int.mul_add,Int.mul_one]
    omega
  unfold digit
  omega

def small (v : Query → Nat) (a b : Nat) :=
  ∀ i k, 5*v (a,b,k,i) ≤ k
def large (v : Query → Nat) (a b : Nat) :=
  ∀ i k, 4*k ≤ 5*(v (a,b,k,i)+1)

theorem lowLimit (r : ∀ n, Input (g n)) {v : Query → Nat} (h : Limit r v)
    (a b : Nat) (e : ∀ n i, 5*(r n).solution (index (g n) a b) i ≤ (g n).U) :
    small v a b := by
  obtain ⟨u,_,f⟩ := h
  intro i k
  obtain ⟨N,z⟩ := f (a,b,k,i)
  rw [← z N (Nat.le_refl _)]
  exact lowDigit k (g (u N)).up (e _ _)

theorem highLimit (r : ∀ n, Input (g n)) {v : Query → Nat} (h : Limit r v)
    (a b : Nat) (e : ∀ n i, 4*(g n).U ≤ 5*(r n).solution (index (g n) a b) i) :
    large v a b := by
  obtain ⟨u,_,f⟩ := h
  intro i k
  obtain ⟨N,z⟩ := f (a,b,k,i)
  rw [← z N (Nat.le_refl _)]
  exact highDigit k (g (u N)).up (e _ _)

theorem later (q : Grid p) {a b k : Nat} (hb : 0 < b) (h : k*b ≤ a*p.m) :
    k*q.T ≤ index q a b := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right q.T h

#print axioms limitExists
#print axioms lowLimit
#print axioms highLimit
end Latch
