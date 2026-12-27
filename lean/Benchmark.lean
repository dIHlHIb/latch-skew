import FixedReads
namespace Latch
open Analysis

-- Draws are numbered from zero in this statement, from one in the text.
def timing (n : Nat) := Draws.draw (Draws.orbit Draws.initial (n/20)) (n%20)

theorem validTiming (n : Nat) : Draws.Bounded (timing n) :=
  Draws.bounds _ _ (by omega)

def sampleSystem (n : Nat) (θ : Four) := chosenSystem (timing n) (validTiming n) θ

def Benchmark (count : Nat) :=
  (∀ m, m < 64 → ∀ θ, Decision (cornerSystem m θ) true) ∧
  (∀ n, n < count → ∀ θ, Decision (sampleSystem n θ) true) ∧
  (∀ θ r, Decision (boxSystem θ r) false) ∧
  (∀ θ c r, Decision (cappedSystem θ c r) true)

theorem collected {batches : Nat} {state : List Nat}
    (e : Draws.Series batches Draws.initial state) : Benchmark (20*batches) := by
  refine ⟨corners,?_,interior,capped⟩
  intro n hn θ
  exact chosen _ _ (e.holds (n/20) (by omega) (n%20) (by omega)) θ

def Realized (s : Nat → Analysis.System) (upper : Bool) :=
  ∃ y, Solution s y ∧ Read s y (fun n => 100*(s n).M) upper

theorem realize {s : Nat → Analysis.System} {upper : Bool} (d : Decision s upper) :
    Realized s upper := by
  obtain ⟨y,e⟩ := d.1
  exact ⟨y,e,d.2 y e⟩

-- First timing vector after skipping the four threshold words.
set_option maxRecDepth 8192 in
theorem firstDraw :
    let u := timing 0
    (u.a,u.b,u.c,u.d,u.e,u.f) =
      (2582143720,779558742,3800886651,3411171951,413690804,2174938060) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem firstBatch : Draws.digest (Draws.batch Draws.initial) = 1293567023629 := by
  decide +kernel

#print axioms collected
#print axioms realize
#print axioms firstDraw
#print axioms firstBatch
end Latch
