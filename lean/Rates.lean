import Energy
namespace Energy

def D (j : Nat) := loss ((j:Int)+1)
def M (j : Nat) := slope (D j)
def delay (j : Nat) :=
  if (j:Int)+1 > 2000 then (2000000*N + 10*D j-1)/(10*D j) else 0

structure Valid (j : Nat) : Prop where
  loss : 0 ≤ D j
  strict : 2000 ≤ j → 0 < D j
  positive : 0 < M j
  c00 : corner (M j) (D j) 0 0
  c10 : corner (M j) (D j) slow 0
  c01 : corner (M j) (D j) 0 fast
  c11 : corner (M j) (D j) slow fast

theorem atStep {x : Sum} {j : Nat} (h : (add x j).ok) : x.ok ∧ Valid j := by
  simp only [add,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨s,d⟩,a⟩,m⟩,w⟩,x⟩,y⟩,z⟩ := h
  refine ⟨s,d,?_,m,w,x,y,z⟩
  unfold D
  omega

theorem validList (l : List Nat) (s : Sum) (h : (l.foldl add s).ok) :
    s.ok ∧ ∀ j ∈ l, Valid j := by
  induction l generalizing s with
  | nil => exact ⟨h,by simp⟩
  | cons a l ih =>
    obtain ⟨p,q⟩ := ih (add s a) h
    have z := atStep p
    refine ⟨z.1,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with e|e
    · subst j; exact z.2
    · exact q _ e

theorem valid (j : Nat) (hj : j < 9360) : Valid j :=
  (validList (List.range 9360) {} barrier.1).2 _ (List.mem_range.mpr hj)

private theorem maximize (a U t x : Int) (lo : 0 ≤ x) (hi : x ≤ U*t) :
    ∃ v, (v = 0 ∨ v = U) ∧ a*x ≤ a*v*t := by
  by_cases p : 0 ≤ a
  · exact ⟨U,Or.inr rfl,by rw [Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_left hi p⟩
  refine ⟨0,Or.inl rfl,?_⟩
  rw [Int.mul_zero,Int.zero_mul]
  exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) lo

-- t clears denominators or represents the time spent in the strip.
theorem rates (j : Nat) (hj : j < 9360) {t u v : Int} (ht : 0 ≤ t)
    (us : 0 ≤ u) (uf : u ≤ slow*t) (vs : 0 ≤ v) (vf : v ≤ fast*t) :
    100*M j*(u+v-1200*D j*t) ≤ H*(42*u+100*v) := by
  have c := valid j hj
  obtain ⟨x,hx,mx⟩ := maximize (100*M j-42*H) _ _ _ us uf
  obtain ⟨y,hy,my⟩ := maximize (100*M j-100*H) _ _ _ vs vf
  have e : corner (M j) (D j) x y = true := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact c.c00
    · exact c.c01
    · exact c.c10
    · exact c.c11
  simp only [corner,decide_eq_true_eq] at e
  have z := Int.mul_le_mul_of_nonneg_right e ht
  simp only [H,Int.sub_mul,Int.add_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc] at z mx my ⊢
  omega

#print axioms valid
#print axioms rates
end Energy
