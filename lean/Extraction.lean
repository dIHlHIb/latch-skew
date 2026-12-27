import Uniform
namespace Latch.Analysis

theorem bridge {x y a b U V k : Int} (p : 0 < U) (q : 0 < V)
    (l : near (4*k) x a U) (r : near (4*k) y b V) (z : near (4*k) (V*a) (U*b) (U*V)) :
    near k (V*x) (U*y) (U*V) := by
  have f := Int.mul_le_mul_of_nonneg_left l.1 (Int.le_of_lt q)
  have g := Int.mul_le_mul_of_nonneg_left l.2 (Int.le_of_lt q)
  have h := Int.mul_le_mul_of_nonneg_left r.1 (Int.le_of_lt p)
  have j := Int.mul_le_mul_of_nonneg_left r.2 (Int.le_of_lt p)
  have := Int.mul_pos p q
  simp only [Int.mul_left_comm V (4*k),Int.mul_left_comm U (4*k),Int.mul_sub V,Int.mul_sub U,
    Int.mul_comm V U] at f g h j
  simp only [near,Int.mul_assoc 4 k,Int.mul_sub] at f g h j z ⊢
  omega

variable {s : Nat → System} {x : Nat → Curve}

def view (s : System) (x : Curve) (v : Query) :=
  digit s.U (x (v.1*s.M/v.2.1) v.2.2.2) v.2.2.1

theorem finiteMax (f : Nat → Nat) (a : Nat) : ∃ N, ∀ i, i ≤ a → f i < N := by
  induction a with
  | zero => exact ⟨f 0+1,fun i h => by rw [Nat.eq_zero_of_le_zero h]; omega⟩
  | succ a ih =>
    obtain ⟨N,e⟩ := ih
    refine ⟨N+f (a+1)+1,?_⟩
    intro i hi
    by_cases h : i = a+1
    · rw [h]; omega
    have := e i (by omega)
    omega

theorem extract (fine : ∀ n, n ≤ (s n).M) (h : Solution s x) (b : ∀ n, Slow (s n) (x n)) :
    ∃ u : Nat → Nat, (∀ n, n ≤ u n) ∧ Uniform (s ∘ u) (x ∘ u) := by
  let f := fun j n => view (s n) (x n) (decode j)
  let d := fun j => 2*(decode j).2.2.1
  have ok (j n : Nat) : f j n ≤ d j :=
    digitBound _ _ _ (s n).up (h.1 n _ _).2
  obtain ⟨u,hu,e⟩ := diagonal f d ok
  refine ⟨u,hu,?_⟩
  intro H k p
  let id := fun a i => code (a,96*k,4*k,i)
  obtain ⟨N,hn⟩ := finiteMax (fun a => id a true+id a false) (H*(96*k))
  refine ⟨N+96*k,?_⟩
  intro n m l r a ha t v ct cv i
  have z : id a i < N := by have := hn a ha; cases i <;> omega
  have j := e (id a i) n m (by omega) (by omega)
  simp only [f,id,decodeCode,view] at j
  exact bridge (s (u n)).up (s (u m)).up
    (closeCell (b (u n)) p (by have := fine (u n); have := hu n; omega) ct i)
    (closeCell (b (u m)) p (by have := fine (u m); have := hu m; omega) cv i)
    (sameDigit (s (u n)).up (s (u m)).up (h.1 _ _ _).1 (h.1 _ _ _).1 j)

#print axioms bridge
#print axioms extract
end Latch.Analysis
