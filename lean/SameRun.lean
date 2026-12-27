import Aligned
namespace Latch
open Analysis

private theorem modelEq {p p' : Setup} {q : Grid p} {q' : Grid p'}
    (x : Input q) (y : Input q') (unit : q.U = q'.U) (ticks : p.m*q.T = p'.m*q'.T)
    (a : x.a = y.a) (b : x.b = y.b) (r : x.A = y.A) : Analysis.model x = Analysis.model y := by
  unfold Analysis.model
  congr 1

def fourTicks (n : Nat) := 4*(n+1)
theorem ticksPos (n : Nat) : 0 < fourTicks n := by unfold fourTicks; omega

def grouped (n : Nat) :=
  testBox (fourTicks n) (ticksPos n) (narrow _ adverseFour) (centreOffsets (fourTicks n))
    (fun i => (inside _ (ticksPos n) i).1)

theorem groupedEq (n : Nat) : alignedSystem adverseFour n = Analysis.model (grouped n) := by
  let q := centreGrid (n+1) (Nat.succ_pos n)
  let p := jitterGrid (fourTicks n) (ticksPos n)
  have eq : q.B = p.B := by
    change 240000*V*1280*((n+1:Nat):Int) = 240000*V*320*((fourTicks n:Int))
    simp [V,fourTicks]
    omega
  have e : q.U = p.U := by unfold Grid.U; rw [eq]
  have m : 1280*(n+1) = 320*fourTicks n := by unfold fourTicks; omega
  apply modelEq (alignedInput adverseFour n) (grouped n) e m
  · funext i
    change (full q adverseFour).a i = (narrow p adverseFour).a i
    simp [full,adverseFour,narrow,Fraction.offset,Fraction.zero,Fraction.rational,eq]
  · funext i
    change (full q adverseFour).b i = (narrow p adverseFour).b i
    have := p.bp
    simp [full,adverseFour,narrow,Fraction.offset,Fraction.one,Fraction.rational,eq]
    omega
  · funext t i
    change supply q (expand centreStarts (n+1)) t i =
      supply p (launches (centreOffsets (fourTicks n)) (fourTicks n)) t i
    have a : expand centreStarts (n+1) i =
        launches (centreOffsets (fourTicks n)) (fourTicks n) i := by
      cases i <;> simp [expand,centreStarts,launches,centreOffsets,earliest,sameStart,
        Triple.shift,Triple.scale,fourTicks] <;> omega
    have w : width i*(aligned 1280 true 413).m*q.T = width i*jitter.m*p.T := by
      rw [Nat.mul_assoc,Nat.mul_assoc]
      exact congrArg (width i * ·) m
    rw [supply,supply,a,w]

theorem leadThenFlip :
    (∃ x, Solution (alignedSystem adverseFour) x) ∧
    ∀ x, Solution (alignedSystem adverseFour) x →
      Lead x ∧ Read (alignedSystem adverseFour) x (fun n => 128000*(n+1)) false := by
  have l := aligned28 adverseFour
  refine ⟨l.1,?_⟩
  intro x h
  refine ⟨l.2 x h,?_⟩
  have f (n : Nat) : n ≤ (alignedSystem adverseFour n).M := by
    change n ≤ 1280*(n+1); omega
  have z : Solution (alignedSystem adverseFour) (fun n => (grouped n).solution) := by
    rw [show alignedSystem adverseFour = (fun n => Analysis.model (grouped n)) from funext groupedEq]
    apply solves grouped (fun _ => rfl)
    intro n
    change n ≤ 320*fourTicks n
    unfold fourTicks; omega
  apply transfer f z h 100 _ (by intro n; change 128000*(n+1) ≤ 100*(1280*(n+1)); omega)
  intro n i
  let p := jitterGrid (fourTicks n) (ticksPos n)
  have w : p.W ≤ p.B*p.B := by rw [precision p rfl]; exact Int.le_refl _
  have a := flipAt ((grouped n).compensated w) (128000*(n+1))
    (by change 27528*fourTicks n ≤ _; unfold fourTicks; omega) i
  rw [groupedEq]
  exact a

#print axioms groupedEq
#print axioms leadThenFlip
end Latch
