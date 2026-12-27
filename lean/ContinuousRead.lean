import ContinuousSolution
import LatchTheorem
namespace Latch
open Analysis

theorem continuousBenchmark :
    (∀ m, m < 64 → ∀ θ, Verdict (cornerSystem m θ) true) ∧
    (∀ n, n < 10000 → ∀ θ, Verdict (sampleSystem n θ) true) ∧
    (∀ θ r, Verdict (boxSystem θ r) false) ∧
    (∀ θ c r, Verdict (cappedSystem θ c r) true) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro m hm θ
    let r := familyVertex m (fun j => full (gridV m j) θ)
    have f (n : Nat) : n ≤ (cornerSystem m θ n).M := by change n ≤ 5*(n+1); omega
    apply conclude f (solves r (fun _ => rfl) f) _ (persistence.1 m hm θ) (by decide)
    intro n
    exact slow413 (r n) rfl (suppliedRates _ (expand (starts m) (n+1)) rfl)
  · intro n hn θ
    let u := fun j => Draws.circuit (timing n) (validTiming n) (threshold (Energy.refineGrid j) θ)
    have f (j : Nat) : j ≤ (sampleSystem n θ j).M := by change j ≤ 1000*(4000+j); omega
    exact conclude f (Draws.solves (g := Energy.refineGrid) u
      (by intro j; change (j:Int) ≤ (j:Int)+1; omega))
      (fun j => slowDraw (timing n) (validTiming n) (threshold (Energy.refineGrid j) θ))
      (persistence.2.1 n hn θ) (by decide)
  · intro θ r
    let u := familyBox (fun j => narrow (gridJ j) θ)
      (fun j => r.offsets (16*(j+1))) (fun _ => r.within _)
    have f (n : Nat) : n ≤ (boxSystem θ r n).M := by change n ≤ 320*(n+1); omega
    apply conclude f (solves u (fun _ => rfl) f) _ (persistence.2.2.1 θ r) (by decide)
    intro n
    exact slow413 (u n) rfl (suppliedRates _ (launches (r.offsets (16*(n+1))) (n+1)) rfl)
  · intro θ c r
    let u := fun n => sources401 (mesh401 n) θ c r
    have f (n : Nat) : n ≤ (cappedSystem θ c r n).M := by change n ≤ 1000*(4000+n); omega
    exact conclude f (Energy.solves401 (g := mesh401) u (by intro n; change (n:Int) ≤ (n:Int)+1; omega))
      (fun n => slow401 (u n)) (persistence.2.2.2 θ c r) (by decide)

def Witness (s : Nat → Analysis.System) (upper : Bool) :=
  ∃ u y, ContinuousSolution s u y ∧ Read (s ∘ u) y (fun n => 100*(s (u n)).M) upper

theorem witness {s : Nat → Analysis.System} {upper : Bool} (h : Verdict s upper) :
    Witness s upper := by
  obtain ⟨u,y,c⟩ := h.1
  exact ⟨u,y,c,(h.2 u y c).1⟩

theorem continuousExamples :
    Witness (cornerSystem 63 adverseFour) true ∧
    Witness (sampleSystem 0 adverseFour) true ∧
    Witness (boxSystem midFour midSix) false ∧
    Witness (cappedSystem adverseFour maxSix midSix) true :=
  ⟨witness (continuousBenchmark.1 63 (by decide) adverseFour),
   witness (continuousBenchmark.2.1 0 (by decide) adverseFour),
   witness (continuousBenchmark.2.2.1 midFour midSix),
   witness (continuousBenchmark.2.2.2 adverseFour maxSix midSix)⟩

#print axioms continuousBenchmark
#print axioms continuousExamples
end Latch
