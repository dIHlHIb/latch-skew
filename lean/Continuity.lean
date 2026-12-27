import Variation
namespace Latch

theorem gridTimes {a c b : Nat} (hb : 0 < b) (lt : a ≤ c) (M : Nat) :
    a*M/b ≤ c*M/b ∧ b*(c*M/b-a*M/b) ≤ (c-a)*M + b := by
  have le : a*M/b ≤ c*M/b :=
    (Nat.le_div_iff_mul_le hb).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right M lt))
  have x := Nat.mod_add_div (a*M) b
  have y := Nat.mod_add_div (c*M) b
  have z := Nat.mod_lt (a*M) hb
  rw [Nat.mul_sub,Nat.sub_mul]
  omega

theorem digitDiff {x y U : Int} {k L : Nat} (pu : 0 < U) (xp : 0 ≤ x) (yp : 0 ≤ y)
    (le : (k:Int)*(x-y) ≤ (L:Int)*U) :
    digit U x k ≤ digit U y k + L := by
  have a := Int.emod_add_ediv ((k:Int)*x) U
  have c := Int.emod_add_ediv ((k:Int)*y) U
  have := Int.emod_nonneg ((k:Int)*x) (Int.ne_of_gt pu)
  have := Int.emod_lt_of_pos ((k:Int)*y) pu
  have d : (k:Int)*x/U < (k:Int)*y/U + L + 1 := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt pu)
    rw [Int.mul_add,Int.mul_add,Int.mul_one,Int.mul_comm U (L:Int)]
    rw [Int.mul_sub] at le
    omega
  have := Int.ediv_nonneg (Int.mul_nonneg (show 0 ≤ (k:Int) by omega) xp) (Int.le_of_lt pu)
  have := Int.ediv_nonneg (Int.mul_nonneg (show 0 ≤ (k:Int) by omega) yp) (Int.le_of_lt pu)
  unfold digit
  omega

private theorem multiply {b k d t M : Nat} {x : Int}
    (span : b*t ≤ d*M+b) (big : 5*k*b ≤ M)
    (le : x ≤ 5*R*(t:Int)) :
    ((b*k:Nat):Int)*x ≤ ((5*k*d+1:Nat):Int)*(R*(M:Int)) := by
  have p := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ ((b*k:Nat):Int) by omega)
  apply Int.le_trans p
  have h : b*k*5*t ≤ (5*k*d+1)*M := by
    have a := Nat.mul_le_mul_left (5*k) span
    rw [Nat.mul_add,← Nat.mul_assoc (5*k) d] at a
    rw [Nat.add_mul,Nat.one_mul]
    have e : b*k*5*t = 5*k*(b*t) := by ac_rfl
    omega
  have a := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (show 0 ≤ R by decide)
  simp only [Int.natCast_mul] at a ⊢
  change R*((b:Int)*k*5*t) ≤ R*((↑(5*k*d+1:Nat):Int)*M) at a
  rw [show (b:Int)*k*(5*R*t)=R*(b*k*5*t) by ac_rfl, Int.mul_left_comm _ R]
  exact a

variable {p : Setup} {q : Grid p}

theorem modGrid (r : Input q) (h : q.H = 240000*V*p.m) (rate : boundedRates r)
    (a c b k : Nat) (i : Bool) (hb : 0 < b) (lt : a ≤ c) (big : 5*k*b ≤ p.m*q.T) :
    let x := observe r (a,b,b*k,i)
    let y := observe r (c,b,b*k,i)
    x ≤ y + (5*k*(c-a)+1) ∧ y ≤ x + (5*k*(c-a)+1) := by
  have u := gridTimes hb lt (p.m*q.T)
  have e (j : Nat) : j*(p.m*q.T)/b = index q j b := by unfold index; rw [Nat.mul_assoc]
  rw [e a,e c] at u
  have z := variation r h rate _ _ u.1 i
  have eq : ((index q c b-index q a b:Nat):Int) =
      (index q c b:Int) - index q a b := Int.ofNat_sub u.1
  have x := (r.range (index q a b) i).2.1
  have y := (r.range (index q c b) i).2.1
  simp only [observe]
  refine ⟨digitDiff q.up x y ?_,digitDiff q.up y x ?_⟩
  · rw [unitEq q h]
    apply multiply u.2 big
    rw [eq]
    rw [Int.neg_mul] at z
    omega
  · rw [unitEq q h]
    apply multiply u.2 big
    rw [eq]
    exact z.2

def Continuous (v : Query → Nat) :=
  ∀ a c b k i, 0 < b → a ≤ c →
    let x := v (a,b,b*k,i)
    let y := v (c,b,b*k,i)
    x ≤ y + (5*k*(c-a)+1) ∧ y ≤ x + (5*k*(c-a)+1)

theorem continuous {g : Nat → Grid p} (r : ∀ n, Input (g n))
    (h : ∀ n, (g n).H = 240000*V*p.m) (rate : ∀ n, boundedRates (r n))
    (hz : ∀ n, n ≤ p.m*(g n).T) {v : Query → Nat} (lim : Limit r v) : Continuous v := by
  obtain ⟨u,hu,f⟩ := lim
  intro a c b k i hb lt
  obtain ⟨N,e⟩ := f (a,b,b*k,i)
  obtain ⟨J,y⟩ := f (c,b,b*k,i)
  let t := N+J+5*k*b
  dsimp only
  rw [← e t (by unfold t; omega),← y t (by unfold t; omega)]
  apply modGrid _ (h _) (rate _) _ _ _ _ _ hb lt
  exact Nat.le_trans (by unfold t; omega) (Nat.le_trans (hu t) (hz (u t)))

#print axioms modGrid
#print axioms continuous
end Latch
