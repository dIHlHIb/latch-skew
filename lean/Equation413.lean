import IntegralEquation
import RationalTime
namespace Latch.Analysis

variable {p : Setup} {q : Grid p}

def model (r : Input q) : System where
  U := q.U
  M := p.m*q.T
  a := r.a
  b := r.b
  A := r.A
  up := q.up
  ap := fun i => (r.boost i).1
  bp := fun i => (r.restore i).1

theorem modelW (r : Input q) : (model r).W = q.W := by
  change 240000*(q.B*V)*((p.m*q.T:Nat):Int) = 240000*(q.B*V)*p.m*q.T
  simp only [Int.natCast_mul,Int.mul_assoc]

theorem solves {g : Nat → Grid p} (r : ∀ n, Input (g n))
    (h : ∀ n, (g n).H = 240000*V*p.m) (fine : ∀ n, n ≤ p.m*(g n).T) :
    Solution (fun n => model (r n)) (fun n => (r n).solution) := by
  constructor
  · intro n t i
    have := (r n).range t i
    have := (r n).bound t i
    change 0 ≤ (r n).solution t i ∧ (r n).solution t i ≤ 2*(g n).U
    omega
  intro H k kp
  obtain ⟨N,z⟩ := smallError r h fine k.toNat
  refine ⟨N,?_⟩
  intro n hn t _ i
  have a := z n hn t i
  dsimp only at a
  rw [Int.toNat_of_nonneg (Int.le_of_lt kp)] at a
  unfold System.budget
  rw [modelW]
  let x := (r n).solution
  change near k (sumField (r n) x t i) ((g n).W*(x t i-(r n).A t i)) ((g n).W*(g n).U)
  have e := Int.mul_nonneg (Int.le_of_lt kp) a.1
  exact ⟨a.2,by unfold x; rw [← Int.neg_sub,Int.mul_neg]; omega⟩

def gridV (m n : Nat) := vertexGrid m (n+1) (Nat.succ_pos _)
def gridJ (n : Nat) := jitterGrid (n+1) (Nat.succ_pos _)

theorem allCorners (m : Nat) (hm : m < 64) (θ : ∀ n, Parameters (gridV m n).U 380 320) :
    let s := fun n => model (familyVertex m θ n)
    (∃ x, Solution s x) ∧ ∀ y, Solution s y → Read s y (fun n => 500*(n+1)) true := by
  intro s
  have f : ∀ n, n ≤ (s n).M := by intro n; change n ≤ 5*(n+1); omega
  have a := solves (familyVertex m θ) (fun _ => rfl) f
  refine ⟨⟨_,a⟩,?_⟩
  intro y b
  apply transfer f a b 100 _ (by intro n; change 500*(n+1) ≤ 100*(5*(n+1)); omega)
  intro n i
  let q := gridV m n
  have w : q.W ≤ q.B*q.B := by rw [precision q rfl]; exact Int.le_refl _
  exact holdAt m hm ((familyVertex m θ n).compensated w) (500*(n+1))
    (by change 220*(n+1) ≤ 500*(n+1); omega) i

theorem allJitter (θ : ∀ n, Parameters (gridJ n).U 321 379)
    (r : Nat → Links) (hr : ∀ n i, (r n i).within (16*(n+1))) :
    let s := fun n => model (familyBox θ r hr n)
    (∃ x, Solution s x) ∧ ∀ y, Solution s y → Read s y (fun n => 32000*(n+1)) false := by
  intro s
  have f : ∀ n, n ≤ (s n).M := by intro n; change n ≤ 320*(n+1); omega
  have a := solves (familyBox θ r hr) (fun _ => rfl) f
  refine ⟨⟨_,a⟩,?_⟩
  intro y b
  apply transfer f a b 100 _ (by intro n; change 32000*(n+1) ≤ 100*(320*(n+1)); omega)
  intro n i
  let q := gridJ n
  have w : q.W ≤ q.B*q.B := by rw [precision q rfl]; exact Int.le_refl _
  exact flipAt ((familyBox θ r hr n).compensated w) (32000*(n+1))
    (by change 27528*(n+1) ≤ 32000*(n+1); omega) i

example :
    let s := fun n => model (insideRun (n+1) (Nat.succ_pos n))
    ∃ x, Solution s x ∧ Read s x (fun n => 32000*(n+1)) false := by
  have a := allJitter (fun _ => centre _) (fun n => centreOffsets (n+1))
    (fun n i => (inside (n+1) (Nat.succ_pos _) i).1)
  obtain ⟨x,h⟩ := a.1
  exact ⟨x,h,a.2 x h⟩

example :
    let s := fun n => model (familyVertex 63 (fun _ => worst _) n)
    ∃ x, Solution s x ∧ Read s x (fun n => 500*(n+1)) true := by
  have a := allCorners 63 (by decide) (fun _ => worst _)
  obtain ⟨x,h⟩ := a.1
  exact ⟨x,h,a.2 x h⟩

#print axioms solves
#print axioms allCorners
#print axioms allJitter
end Latch.Analysis
