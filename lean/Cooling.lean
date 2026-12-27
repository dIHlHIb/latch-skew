import Barrier
namespace Energy

variable {q : Units}
structure Tail (q : Units) where
  s : Nat → Int
  nonneg : ∀ t, 0 ≤ s t
  initial : s q.stop < 9360*q.w
  loss : ∀ (t j : Nat), q.stop ≤ t → j < 9360 → (j:Int)*q.w ≤ s t →
    s t ≤ ((j:Int)+1)*q.w → s (t+1)-s t ≤ -(1200*D j*q.C*q.G)

theorem decreasing (x : Tail q) (t : Nat) (ht : q.stop ≤ t) : x.s (t+1) ≤ x.s t := by
  have drop (k : Nat) (hk : q.stop ≤ k) (hi : x.s k < 9360*q.w) : x.s (k+1) ≤ x.s k := by
    let j := (x.s k/q.w).toNat
    have l := Int.ediv_nonneg (x.nonneg k) (Int.le_of_lt q.wp)
    have e : (j:Int) = x.s k/q.w := Int.toNat_of_nonneg l
    have m := (Int.ediv_lt_iff_lt_mul q.wp).mpr hi
    have hj : j < 9360 := by omega
    have a := Int.emod_add_ediv (x.s k) q.w
    have b := Int.emod_nonneg (x.s k) (Int.ne_of_gt q.wp)
    have c := Int.emod_lt_of_pos (x.s k) q.wp
    have u := x.loss k j hk hj (by rw [e,Int.mul_comm]; omega)
      (by rw [e,Int.add_mul,Int.one_mul,Int.mul_comm]; omega)
    have := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
      (show (0:Int) ≤ 1200 by decide) (valid j hj).loss) (Int.le_of_lt q.cp)) (Int.le_of_lt q.gp)
    omega
  apply drop t ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n with
  | zero => exact x.initial
  | succ n ih => exact Int.lt_of_le_of_lt (drop (q.stop+n) (by omega) ih) ih

theorem laterSmaller (x : Tail q) (t u : Nat) (ht : q.stop ≤ t) (le : t ≤ u) :
    x.s u ≤ x.s t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact Int.le_refl _
  | succ d ih => exact Int.le_trans (decreasing x (t+d) (by omega)) ih

theorem waitBound (q : Units) (j : Nat) (lo : 2000 ≤ j) (hi : j < 9360) :
    0 ≤ delay j ∧ q.w ≤ ((q.F*(delay j).toNat:Nat):Int)*(1200*D j*q.C*q.G) := by
  have h := (valid j hi).strict lo
  have a : 2000000*N ≤ 10*D j*delay j := by
    unfold delay
    rw [if_pos (show (j:Int)+1 > 2000 by omega)]
    have := Int.emod_add_ediv (2000000*N+10*D j-1) (10*D j)
    have := Int.emod_lt_of_pos (2000000*N+10*D j-1) (show 0 < 10*D j by omega)
    omega
  have b : 0 ≤ delay j := by
    have e := delayBound (C := 1) (f := 0) (by decide) j hi (fun _ => rfl) (by
      intro _; rw [Int.mul_zero]; decide)
    omega
  refine ⟨b,?_⟩
  rw [Int.natCast_mul,Int.toNat_of_nonneg b]
  have m : 240000000*N ≤ 1200*D j*delay j := by rw [Int.mul_assoc] at a ⊢; omega
  have e := Int.mul_le_mul_of_nonneg_right m (Int.le_of_lt
    (Int.mul_pos (Int.mul_pos (show (0:Int) < q.F by have := q.fine; omega) q.cp) q.gp))
  calc
    _ = 240000000*N*(q.F*q.C*q.G) := by unfold Units.w; ac_rfl
    _ ≤ _ := e
    _ = _ := by generalize D j = d; generalize delay j = z; ac_rfl

theorem oneStrip (x : Tail q) (j : Nat) (lo : 2000 ≤ j) (hi : j < 9360)
    (t : Nat) (ht : q.stop ≤ t) (start : x.s t ≤ ((j:Int)+1)*q.w) :
    x.s (t+q.F*(delay j).toNat) ≤ (j:Int)*q.w := by
  have drift (n : Nat) :
      x.s (t+n) ≤ (j:Int)*q.w ∨
      x.s (t+n) ≤ x.s t - (n:Int)*(1200*D j*q.C*q.G) := by
    induction n with
    | zero => right; simp
    | succ n ih =>
      have g := decreasing x (t+n) (by omega)
      by_cases e : x.s (t+n) ≤ (j:Int)*q.w
      · exact Or.inl (Int.le_trans g e)
      have a := ih.resolve_left e
      have step := x.loss (t+n) j (by omega) hi (by omega)
        (Int.le_trans (laterSmaller x _ _ ht (by omega)) start)
      right
      rw [Int.ofNat_succ,Int.add_mul,Int.one_mul,← Nat.add_assoc]
      omega
  have h := (waitBound q j lo hi).2
  have := drift (q.F*(delay j).toNat)
  rw [Int.add_mul,Int.one_mul] at start
  omega

theorem delayNonneg (j : Nat) (hj : j ≤ 9360) : 0 ≤ total delay (List.range j) := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [nextSum]
    have : 0 ≤ delay j := by
      have h := delayBound (C := 1) (f := 0) (by decide) j hj (fun _ => rfl)
        (by intro _; rw [Int.mul_zero]; decide)
      omega
    have := ih (by omega)
    omega

theorem cool (x : Tail q) (j : Nat) (hj : j ≤ 9360) (t : Nat) (ht : q.stop ≤ t)
    (start : x.s t ≤ (j:Int)*q.w) :
    x.s (t+q.F*(total delay (List.range j)).toNat) ≤ 2000*q.w := by
  induction j generalizing t with
  | zero =>
    have z := laterSmaller x t (t+q.F*(total delay (List.range 0)).toNat) ht (by omega)
    have := q.wp
    simp only [Int.natCast_zero,Int.zero_mul] at start
    omega
  | succ j ih =>
    by_cases small : j < 2000
    · have e := Int.mul_le_mul_of_nonneg_right (show ((j+1:Nat):Int) ≤ 2000 by omega) (Int.le_of_lt q.wp)
      exact Int.le_trans (laterSmaller x _ _ ht (by omega)) (Int.le_trans start e)
    have lo : 2000 ≤ j := by omega
    rw [Int.ofNat_succ] at start
    have a := oneStrip x j lo hj t ht start
    have b := ih (by omega) _ (by omega) a
    rw [nextSum,Int.toNat_add (delayNonneg _ (by omega)) (waitBound q j lo hj).1,
      Nat.mul_add,Nat.add_comm (q.F*_),← Nat.add_assoc]
    exact b

theorem afterStop (x : Tail q) (t : Nat) (ht : 88651*q.F ≤ t) : x.s t ≤ 2000*q.w := by
  have h := cool x 9360 (by decide) q.stop (Nat.le_refl _) (Int.le_of_lt x.initial)
  change x.s (q.stop+q.F*(total delay stripsList).toNat) ≤ _ at h
  rw [← totals.2,strips] at h
  change x.s (q.stop+q.F*44651) ≤ _ at h
  exact Int.le_trans (laterSmaller x _ _ (by omega) (by unfold Units.stop; omega)) h

def Path.tail (x : Path q) : Tail q where
  s := x.s
  nonneg := x.nonneg
  initial := below x q.stop
  loss := by
    intro t j ht hj l h
    have z := x.law t j hj l h
    have a := x.off t ht
    rw [a.1,a.2,Int.sub_self,Int.sub_self,Int.add_zero,Int.zero_sub,Int.neg_mul] at z
    exact z

theorem path401 (x : Path q) (t : Nat) (ht : 88651*q.F ≤ t) : x.s t ≤ 2000*q.w :=
  afterStop x.tail t ht

#print axioms afterStop
#print axioms oneStrip
#print axioms cool
#print axioms path401
end Energy
