import EnergyCore
namespace Energy

def put (x : Int) : List Int → List Int
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::put x ys

def order : List Int → List Int
  | [] => []
  | x::xs => put x (order xs)

theorem putPerm (x : Int) (l : List Int) : (put x l).Perm (x::l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem putSorted (x : Int) {l : List Int} (h : l.Pairwise (· ≤ ·)) :
    (put x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [put]
  | cons y ys ih =>
    have ⟨a,b⟩ := List.pairwise_cons.mp h
    rw [put]
    split
    · rename_i p
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with e|e
      · subst z; exact p
      exact Int.le_trans p (a z e)
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih b⟩
    intro z hz
    rcases List.mem_cons.mp ((putPerm x ys).subset hz) with e|e
    · omega
    exact a z e

theorem orderEq (l : List Int) : order l = l.mergeSort := by
  have r : (order l).Pairwise (· ≤ ·) ∧ (order l).Perm l := by
    induction l with
    | nil => simp [order]
    | cons x xs ih => exact ⟨putSorted x ih.1,(putPerm x _).trans (ih.2.cons _)⟩
  refine List.Perm.eq_of_sorted (le := (· ≤ ·)) (by intros; omega) r.1 ?_
    (r.2.trans (List.mergeSort_perm _ _).symm)
  have a := List.sorted_mergeSort (le := fun x y : Int => decide (x ≤ y))
    (by simp; intros; omega) (by simp; intros; omega) l
  simpa only [decide_eq_true_eq] using a

#print axioms orderEq
end Energy
