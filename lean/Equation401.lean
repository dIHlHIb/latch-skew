import EnergyLimits
import IntegralEquation
namespace Energy
open Latch Latch.Analysis

variable {q : Units}
def model (s : Sources q) : Latch.Analysis.System where
  U := q.U
  M := 1000*q.F
  a := s.a
  b := s.b
  A := fun t i => s.charge t i*q.G
  up := q.up
  ap := by intro i; have := (s.boost i).1; have := q.wp; omega
  bp := by intro i; have := (s.restore i).1; have := q.wp; omega

theorem modelW (s : Sources q) : (model s).W = q.W := by
  change 240000*q.U*((1000*q.F:Nat):Int) = 240000000*q.U*q.F
  rw [Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm q.U]
  change 240000*(1000*(q.U*q.F)) = _
  rw [← Int.mul_assoc 240000,Int.mul_assoc 240000000]
  rfl

variable {g : Nat → Units}
theorem solves401 (s : ∀ n, Sources (g n)) (prec : ∀ n : Nat, (n:Int) ≤ (g n).G) :
    Solution (fun n => model (s n)) (fun n => (s n).circuit.flow) := by
  constructor
  · intro n t i
    have z := (s n).circuit.range t i
    exact ⟨z.1,z.2.2⟩
  intro h k p
  obtain ⟨N,e⟩ := accurate s prec (h*1000) k.toNat
  refine ⟨N,?_⟩
  intro n hn t ht i
  change t ≤ h*(1000*(g n).F) at ht
  rw [← Nat.mul_assoc] at ht
  have z := e n hn t ht i
  dsimp only [Circuit.error] at z
  rw [Int.toNat_of_nonneg (Int.le_of_lt p),Int.mul_comm (g n).U] at z
  unfold Latch.Analysis.System.budget
  rw [modelW]
  let c := (s n).circuit
  change near k (c.currentSum t i) ((g n).W*(c.flow t i-c.A t i*(g n).G))
    ((g n).W*(g n).U)
  have a := Int.mul_nonneg (Int.le_of_lt p) z.1
  exact ⟨z.2,by unfold c; rw [← Int.neg_sub,Int.mul_neg]; omega⟩

theorem entireBox (s : ∀ n, Sources (g n)) (fine : ∀ n, n ≤ (g n).F)
    (prec : ∀ n : Nat, (n:Int) ≤ (g n).G) :
    let r := fun n => model (s n)
    (∃ x, Solution r x) ∧ ∀ y, Solution r y →
      ∀ a b, 0 < b → 88651*b ≤ a*1000 → Read r y (fun n => ticks (g n) a b) true := by
  intro r
  have f : ∀ n, n ≤ (r n).M := by
    intro n
    change n ≤ 1000*(g n).F
    have := fine n
    omega
  have z := solves401 s prec
  refine ⟨⟨_,z⟩,?_⟩
  intro y h a b hb ha
  have le (n : Nat) : ticks (g n) a b ≤ a*(r n).M := by
    change a*1000*(g n).F/b ≤ a*(1000*(g n).F)
    rw [← Nat.mul_assoc]
    exact Nat.div_le_self _ _
  apply transfer f z h a _ le
  intro n i
  have later : 88651*(g n).F ≤ ticks (g n) a b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ ha
  exact ((s n).holds _ later i).2

example :
    let r := fun n => model (unequal (refineGrid n))
    ∃ x, Solution r x ∧ Read r x (fun n => ticks (refineGrid n) 100 1) true := by
  have z := entireBox (g := refineGrid) (fun _ => unequal _) (by intro n; simp [refineGrid])
    (by intro n; simp [refineGrid]; omega)
  obtain ⟨x,h⟩ := z.1
  exact ⟨x,h,z.2 x h 100 1 (by decide) (by decide)⟩

#print axioms solves401
#print axioms entireBox
end Energy
