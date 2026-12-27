import Rates
namespace Energy

def total (x : Nat → Int) : List Nat → Int
  | [] => 0
  | j::l => x j + total x l

theorem fold (l : List Nat) (s : Sum) :
    (l.foldl add s).area = s.area + total M l ∧
    (l.foldl add s).fs = s.fs + total delay l := by
  induction l generalizing s with
  | nil => simp [total]
  | cons j l ih =>
    rw [List.foldl_cons,(ih (add s j)).1,(ih (add s j)).2]
    change (s.area + M j) + total M l = _ ∧ (s.fs + delay j) + total delay l = _
    simp only [total,Int.add_assoc,and_self]

def stripsList := List.range 9360

theorem totals : audit.area = total M stripsList ∧ audit.fs = total delay stripsList := by
  simpa only [Int.zero_add] using (fold stripsList {})

-- Each complete upward crossing supplies a time and two injection integrals
-- in common integer units. C is the common scale for time in ps.
structure Crossing (C : Int) where
  t : Nat → Int
  u : Nat → Int
  v : Nat → Int
  time : ∀ j, j < 9360 → 0 ≤ t j
  rise : ∀ j, j < 9360 → 0 ≤ u j ∧ u j ≤ slow*t j
  fall : ∀ j, j < 9360 → 0 ≤ v j ∧ v j ≤ fast*t j
  cross : ∀ j, j < 9360 → 240000*N*C ≤ u j + v j - 1200*D j*t j

theorem onStrip {C : Int} (x : Crossing C) (j : Nat) (h : j < 9360) :
    100*M j*(240000*N*C) ≤ H*(42*x.u j+100*x.v j) := by
  have m := (valid j h).positive
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (x.cross j h)
    (show 0 ≤ 100*M j by omega))
    (rates j h (x.time j h) (x.rise j h).1 (x.rise j h).2 (x.fall j h).1 (x.fall j h).2)

theorem sumCross {C : Int} (x : Crossing C) (l : List Nat) (h : ∀ j ∈ l, j < 9360) :
    100*total M l*(240000*N*C) ≤ H*(42*total x.u l+100*total x.v l) := by
  induction l with
  | nil => simp [total]
  | cons j l ih =>
    have z := onStrip x j (h _ List.mem_cons_self)
    have g := ih (fun i e => h i (List.mem_cons_of_mem _ e))
    simp only [total,Int.mul_add,Int.add_mul,H] at z g ⊢
    omega

structure Cap where
  x : Int
  y : Int
  z : Int

def Cap.admissible (a : Cap) (C : Int) :=
  0 ≤ a.x ∧ a.x ≤ 401*C ∧ 0 ≤ a.y ∧ a.y ≤ 401*C ∧ 0 ≤ a.z ∧ a.z ≤ 401*C

def Cap.available (a : Cap) := 120*N*N*(a.x+a.y+a.z)

theorem integrate {C : Int} (pos : 0 < C) (a b : Cap)
    (ha : a.admissible C) (hb : b.admissible C) (x : Crossing C)
    (u : total x.u stripsList ≤ a.available) (v : total x.v stripsList ≤ b.available) :
    audit.area * 2000000 ≤ budget := by
  have h := sumCross x stripsList (fun _ e => List.mem_range.mp e)
  rw [← totals.1,Int.mul_assoc,Int.mul_left_comm (audit.area)] at h
  apply Int.le_of_mul_le_mul_right _ pos
  rw [Int.mul_right_comm (audit.area)]
  simp only [budget,Cap.available,Cap.admissible,N,H] at ha hb u v h ⊢
  omega

theorem delayBound {C : Int} (p : 0 < C) (j : Nat) (hj : j < 9360) {f : Int}
    (low : j < 2000 → f = 0) (high : 2000 ≤ j → 10*D j*f ≤ 2000000*N*C) :
    f ≤ delay j*C := by
  unfold delay
  split
  · have e := (valid j hj).strict (by omega)
    have m : 0 < 10*D j := by omega
    have w := Int.emod_add_ediv (2000000*N+10*D j-1) (10*D j)
    have := Int.emod_lt_of_pos (2000000*N+10*D j-1) m
    have b : 2000000*N ≤ 10*D j*((2000000*N+10*D j-1)/(10*D j)) := by omega
    apply Int.le_of_mul_le_mul_left _ m
    rw [← Int.mul_assoc]
    exact Int.le_trans (high (by omega)) (Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt p))
  rw [low (by omega),Int.zero_mul]
  exact Int.le_refl _

structure Decay (C settled : Int) where
  fs : Nat → Int
  low : ∀ j, j < 2000 → fs j = 0
  nonneg : ∀ j, j < 9360 → 0 ≤ fs j
  high : ∀ j, j < 9360 → 2000 ≤ j → 10*D j*fs j ≤ 2000000*N*C
  complete : (settled-44000)*C ≤ total fs stripsList

theorem settle {C s : Int} (p : 0 < C) (x : Decay C s) : s ≤ 44000+audit.fs := by
  have sum (l : List Nat) (h : ∀ j ∈ l, j < 9360) : total x.fs l ≤ total delay l*C := by
    induction l with
    | nil => simp [total]
    | cons j l ih =>
      have e := h _ List.mem_cons_self
      have b := delayBound p j e (x.low j) (x.high j e)
      have := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      rw [total,total,Int.add_mul]
      omega
  have v := sum stripsList (fun _ e => List.mem_range.mp e)
  rw [← totals.2] at v
  have := Int.le_of_mul_le_mul_right (Int.le_trans x.complete v) p
  omega

#print axioms totals
#print axioms sumCross
#print axioms integrate
#print axioms settle
end Energy
