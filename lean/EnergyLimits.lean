import WholeBox
namespace Energy
open Latch

variable {q : Units}
-- The first two entries of a query specify time in ps.
def ticks (q : Units) (a b : Nat) := a*1000*q.F/b
def sample (s : Sources q) (v : Query) :=
  digit q.U (s.circuit.flow (ticks q v.1 v.2.1) v.2.2.2) v.2.2.1

variable {g : Nat → Units}
def Limit401 (s : ∀ n, Sources (g n)) (v : Query → Nat) :=
  ∃ u : Nat → Nat, (∀ n, n ≤ u n) ∧
    ∀ a : Query, ∃ N, ∀ n, N ≤ n → sample (s (u n)) a = v a

theorem exists401 (s : ∀ n, Sources (g n)) : ∃ v, Limit401 s v := by
  let f := fun j n => sample (s n) (decode j)
  let b := fun j => 2*(decode j).2.2.1
  have hb : ∀ j n, f j n ≤ b j := by
    intro j n
    exact digitBound _ _ _ (g n).up ((s n).circuit.range _ _).2.2
  obtain ⟨u,h,e⟩ := diagonal f b hb
  refine ⟨fun v => sample (s (u (code v+1))) v,u,h,fun v => ⟨code v+1,?_⟩⟩
  intro n hn
  simpa only [f,decodeCode] using e (code v) n (code v+1) hn (Nat.lt_succ_self _)

theorem after401 (s : ∀ n, Sources (g n)) (v : Query → Nat) (l : Limit401 s v)
    (a b : Nat) (hb : 0 < b) (ha : 88651*b ≤ a*1000) : small v a b := by
  obtain ⟨u,_,e⟩ := l
  intro i k
  obtain ⟨N,h⟩ := e (a,b,k,i)
  rw [← h N (Nat.le_refl _)]
  have later : 88651*(g (u N)).F ≤ ticks (g (u N)) a b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ ha
  exact lowDigit k (g (u N)).up (((s (u N)).holds _ later i).2)

theorem enough (q : Units) : (q.F:Int)*q.G ≤ q.U := by
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q.C by have := q.cp; omega)
    (show 0 ≤ (q.F:Int) by omega)
  rw [Int.mul_one] at h
  have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt q.gp)
  have f := Int.mul_nonneg (show 0 ≤ (q.F:Int) by omega) (Int.le_of_lt q.gp)
  simp only [Units.U,Units.w,N,Int.mul_assoc] at h' ⊢
  omega

-- On every fixed time interval the normalized error in the field sum
-- tends to zero when voltage precision grows along with temporal resolution.
def Accurate (s : ∀ n, Sources (g n)) :=
  ∀ horizon k : Nat, ∃ N, ∀ n, N ≤ n → ∀ t, t ≤ horizon*(g n).F → ∀ i,
    let err := (s n).circuit.error t i
    0 ≤ err ∧ (k:Int)*err ≤ (g n).U*(g n).W

theorem accurate (s : ∀ n, Sources (g n)) (prec : ∀ n : Nat, (n:Int) ≤ (g n).G) : Accurate s := by
  intro horizon k
  refine ⟨k*horizon,?_⟩
  intro n hn t ht i
  have a := (s n).circuit.sumError t i
  refine ⟨a.1,?_⟩
  have l := Int.mul_le_mul_of_nonneg_left a.2 (show 0 ≤ (k:Int) by omega)
  rw [← Int.mul_assoc] at l
  apply Int.le_trans l
  apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt (g n).positive)
  apply Int.le_trans _ (enough _)
  have m := Nat.mul_le_mul_left k ht
  rw [← Nat.mul_assoc] at m
  have e := Int.mul_le_mul_of_nonneg_right
    (Int.le_trans (Int.ofNat_le.mpr hn) (prec n)) (show 0 ≤ ((g n).F:Int) by omega)
  rw [Int.mul_comm ((g n).F:Int)]
  exact Int.le_trans (by simpa only [Int.natCast_mul] using Int.ofNat_le.mpr m) e

theorem limit401 (s : ∀ n, Sources (g n)) (fine : ∀ n, n ≤ (g n).F)
    (prec : ∀ n : Nat, (n:Int) ≤ (g n).G) :
    (∀ k : Nat, ∃ N, ∀ n, N ≤ n → k ≤ (g n).F) ∧
    Accurate s ∧ (∃ v, Limit401 s v) ∧
    ∀ v, Limit401 s v → ∀ a b, 0 < b → 88651*b ≤ a*1000 → small v a b :=
  ⟨fun k => ⟨k,fun n hn => Nat.le_trans hn (fine n)⟩,accurate s prec,exists401 s,after401 s⟩

def refineGrid (n : Nat) : Units := ⟨4000+n,1,(n:Int)+1,by omega,by decide,by omega⟩

example : ∃ v, Limit401 (fun n => unequal (refineGrid n)) v ∧ small v 100 1 := by
  have h := limit401 (g := refineGrid) (fun n => unequal _) (by intro n; simp [refineGrid])
    (by intro n; simp [refineGrid]; omega)
  obtain ⟨v,z⟩ := h.2.2.1
  exact ⟨v,z,h.2.2.2 v z _ _ (by decide) (by decide)⟩

#print axioms exists401
#print axioms accurate
#print axioms limit401
end Energy
