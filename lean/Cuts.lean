import Hinges
namespace Energy

def cuts (i : Int) :=
  ([0,i,i-3200,i-6200,3200,6200].filter fun x => 0 ≤ x && x ≤ i).mergeSort

def topStep (i b : Int) (p : Int × Int) :=
  if p.1 < p.2 then max b (piece i p.1 p.2) else b

def top (i : Int) :=
  ((cuts i).zip (cuts i).tail).foldl (topStep i) (-1000*N*N)

private theorem firstBound (i : Int) (l : List (Int × Int)) (b : Int) :
    b ≤ l.foldl (topStep i) b := by
  induction l generalizing b with
  | nil => exact Int.le_refl _
  | cons p l ih =>
    apply Int.le_trans _ (ih _)
    unfold topStep
    split <;> omega

theorem topBound (i : Int) {p q : Int} (pq : p < q)
    (mem : (p,q) ∈ (cuts i).zip (cuts i).tail) : piece i p q ≤ top i := by
  unfold top
  generalize (cuts i).zip (cuts i).tail = l at *
  generalize -1000*N*N = b
  induction l generalizing b with
  | nil => simp at mem
  | cons a l ih =>
    rcases List.mem_cons.mp mem with e|e
    · subst a
      apply Int.le_trans _ (firstBound i l (topStep i b (p,q)))
      simp [topStep,pq]; omega
    exact ih e _

theorem bracket (T x i a : Int) (s : List Int)
    (sorted : (a::s).Pairwise (· ≤ ·)) (lt : a < i) (last : i ∈ a::s)
    (l : a*T ≤ x) (r : x ≤ i*T) :
    ∃ p q, (p,q) ∈ (a::s).zip s ∧ p < q ∧ p*T ≤ x ∧ x ≤ q*T ∧
      ∀ y ∈ a::s, y ≤ p ∨ q ≤ y := by
  induction s generalizing a with
  | nil => simp at last; omega
  | cons b s ih =>
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp sorted
    have ab := low b List.mem_cons_self
    have ib : i ∈ b::s := (List.mem_cons.mp last).resolve_left (by omega)
    by_cases e : a < b ∧ x ≤ b*T
    · refine ⟨a,b,List.mem_cons_self,e.1,l,e.2,?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with e|e|e
      · omega
      · omega
      · exact Or.inr ((List.pairwise_cons.mp tail).1 y e)
    have z : b*T ≤ x := by
      by_cases h : a = b
      · subst b; exact l
      omega
    have h : b < i := by
      have q := (List.mem_cons.mp ib)
      rcases q with he|he
      · subst b; omega
      have := (List.pairwise_cons.mp tail).1 i he
      by_cases f : b = i
      · subst b; omega
      omega
    obtain ⟨p,q,m,pq,v,w,f⟩ := ih b tail h ib z
    refine ⟨p,q,List.mem_cons_of_mem _ m,pq,v,w,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with hy|hy
    · have pm := (List.of_mem_zip m).1
      have t := low p pm
      omega
    · exact f y hy

theorem bracketCuts (i T x : Int) (pos : 0 < i) (tp : 0 < T)
    (l : 0 ≤ x) (r : x ≤ i*T) :
    ∃ p q, (p,q) ∈ (cuts i).zip (cuts i).tail ∧ p < q ∧ p*T ≤ x ∧ x ≤ q*T ∧
      ∀ y ∈ cuts i, y ≤ p ∨ q ≤ y := by
  have a : 0 ∈ cuts i := by simp [cuts,Int.le_of_lt pos]
  have b : i ∈ cuts i := by simp [cuts,Int.le_of_lt pos]
  have sorted : (cuts i).Pairwise (· ≤ ·) := by
    unfold cuts
    have z := List.sorted_mergeSort (le := fun x y : Int => decide (x ≤ y))
      (by simp; intros; omega) (by simp; intros; omega)
      ([0,i,i-3200,i-6200,3200,6200].filter fun y => 0 ≤ y && y ≤ i)
    simpa only [decide_eq_true_eq] using z
  generalize cuts i = c at *
  cases c with
  | nil => simp at b
  | cons u s =>
    have u0 : u ≤ 0 := by
      rcases List.mem_cons.mp a with e|e
      · omega
      exact (List.pairwise_cons.mp sorted).1 _ e
    exact bracket T x i u s sorted (by omega) b
      (Int.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg u0 (Int.le_of_lt tp)) l) r

#print axioms topBound
#print axioms bracketCuts
end Energy
