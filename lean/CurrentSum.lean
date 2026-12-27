import Continuity
namespace Latch
variable {p : Setup} {q : Grid p}

-- Left Riemann sum in units of 1/(WU) volts.
def sumField (r : Input q) (x : Nat → Bool → Int) (t : Nat) (i : Bool) :=
  (List.range t).foldl (fun y j => y + r.force (x j) i) 0

def IntegralGrid (r : Input q) (x : Nat → Bool → Int) :=
  ∀ t i, q.W*(x t i-r.A t i) ≤ sumField r x t i ∧
    sumField r x t i < q.W*(x t i-r.A t i+1)

theorem uniqueGrid (r : Input q) (x : Nat → Bool → Int) (h : IntegralGrid r x) :
    x = r.solution := by
  have e (t : Nat) : (∀ i, sumField r x t i = r.primitive t i) → x t = r.solution t := by
    intro f
    funext i
    have a := h t i
    rw [f] at a
    have b := r.discrepancy t i
    rw [Int.mul_add,Int.mul_one] at a
    have g := q.wp
    have le (y z : Int) (lt : q.W*y < q.W*z+q.W) : y ≤ z := by
      apply Int.le_of_not_gt
      intro l
      have z1 := Int.mul_le_mul_of_nonneg_left (show z+1 ≤ y by omega) (Int.le_of_lt g)
      rw [Int.mul_add,Int.mul_one] at z1
      omega
    have := le (x t i-r.A t i) (r.solution t i-r.A t i) (by omega)
    have := le (r.solution t i-r.A t i) (x t i-r.A t i) (by omega)
    omega
  funext t
  apply e
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    have y : sumField r x (t+1) i = sumField r x t i + r.force (x t) i := by
      unfold sumField
      rw [List.range_succ,List.foldl_append]
      rfl
    rw [y,e t ih,ih i]
    rfl

variable {g : Nat → Grid p}

def UniformError (r : ∀ n, Input (g n)) :=
  ∀ k : Nat, ∃ N, ∀ n, N ≤ n → ∀ t i,
    let x := (r n).solution
    let err := sumField (r n) x t i - (g n).W*(x t i-(r n).A t i)
    0 ≤ err ∧ (k:Int)*err ≤ (g n).W*(g n).U

theorem smallError (r : ∀ n, Input (g n))
    (h : ∀ n, (g n).H = 240000*V*p.m) (hz : ∀ n, n ≤ p.m*(g n).T) :
    UniformError r := by
  intro k
  refine ⟨k,?_⟩
  intro n hn t i
  have u : (k:Int) ≤ (g n).U := by
    have := hz n
    rw [unitEq _ (h n)]
    unfold R V
    omega
  have b := (r n).discrepancy t i
  dsimp only [sumField]
  rw [(r n).integral]
  refine ⟨b.1,?_⟩
  rw [Int.mul_comm (g n).W (g n).U]
  exact Int.mul_le_mul u (Int.le_of_lt b.2) b.1 (Int.le_of_lt (g n).up)

-- One subsequence is used for all observation times and precisions.
def IntegralLimit (r : ∀ n, Input (g n)) (v : Query → Nat) :=
  (∀ n, IntegralGrid (r n) (r n).solution) ∧ UniformError r ∧ Limit r v ∧ Continuous v

theorem integralLimit (r : ∀ n, Input (g n))
    (h : ∀ n, (g n).H = 240000*V*p.m) (rate : ∀ n, boundedRates (r n))
    (hz : ∀ n, n ≤ p.m*(g n).T) {v : Query → Nat} (l : Limit r v) :
    IntegralLimit r v :=
  ⟨fun n => (r n).riemann,smallError r h hz,l,continuous r h rate hz l⟩

#print axioms uniqueGrid
#print axioms smallError
#print axioms integralLimit
end Latch
