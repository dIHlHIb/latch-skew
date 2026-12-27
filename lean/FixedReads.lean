import FixedInputs
namespace Latch
open Analysis

-- Read at 100 ps. true selects retention and false inversion.
def Decision (s : Nat → Analysis.System) (upper : Bool) :=
  (∃ x, Solution s x) ∧ ∀ y, Solution s y →
    Read s y (fun n => 100*(s n).M) upper

def cornerSystem (m : Nat) (θ : Four) (n : Nat) :=
  Analysis.model (familyVertex m (fun j => full (gridV m j) θ) n)
def boxSystem (θ : Four) (r : Six) (n : Nat) :=
  Analysis.model (familyBox (fun j => narrow (gridJ j) θ)
    (fun j => r.offsets (16*(j+1))) (fun _ => r.within _) n)
def cappedSystem (θ : Four) (c r : Six) (n : Nat) :=
  Energy.model (sources401 (mesh401 n) θ c r)
def chosenSystem (u : Draws.Starts) (b : Draws.Bounded u) (θ : Four) :=
  Draws.Run u b (fun n => threshold (Energy.refineGrid n) θ)

theorem corners (m : Nat) (h : m < 64) (θ : Four) :
    Decision (cornerSystem m θ) true := by
  have z := allCorners m h (fun j => full (gridV m j) θ)
  have time : (fun n => 100*(cornerSystem m θ n).M) = (fun n => 500*(n+1)) := by
    funext n; change 100*(5*(n+1)) = _; omega
  unfold Decision
  rw [time]
  exact z

theorem interior (θ : Four) (r : Six) : Decision (boxSystem θ r) false := by
  have z := allJitter (fun j => narrow (gridJ j) θ)
    (fun j => r.offsets (16*(j+1))) (fun _ => r.within _)
  have time : (fun n => 100*(boxSystem θ r n).M) = (fun n => 32000*(n+1)) := by
    funext n; change 100*(320*(n+1)) = _; omega
  unfold Decision
  rw [time]
  exact z

theorem capped (θ : Four) (c r : Six) : Decision (cappedSystem θ c r) true := by
  have z := Energy.entireBox (g := mesh401) (fun n => sources401 (mesh401 n) θ c r)
    (by intro n; change n ≤ 4000+n; omega) (by intro n; change (n:Int) ≤ (n:Int)+1; omega)
  have time : (fun n => 100*(cappedSystem θ c r n).M) = (fun n => Energy.ticks (mesh401 n) 100 1) := by
    funext n
    change 100*(1000*(mesh401 n).F) = 100*1000*(mesh401 n).F/1
    rw [Nat.div_one,Nat.mul_assoc]
  unfold Decision
  rw [time]
  exact ⟨z.1,fun y h => z.2 y h _ _ (by decide) (by decide)⟩

theorem chosen (u : Draws.Starts) (b : Draws.Bounded u) (h : Draws.Safe u) (θ : Four) :
    Decision (chosenSystem u b θ) true := by
  obtain ⟨p,e⟩ := Draws.retains u b h
  have time : (fun n => 100*(chosenSystem u b θ n).M) =
      (fun n => 100000*(Energy.refineGrid n).F) := by
    funext n; change 100*(1000*(Energy.refineGrid n).F) = _; omega
  unfold Decision
  rw [time]
  exact e (fun n => threshold (Energy.refineGrid n) θ)

example : Decision (cornerSystem 63 adverseFour) true := corners _ (by decide) _
example : Decision (boxSystem midFour midSix) false := interior _ _
example : Decision (cappedSystem adverseFour maxSix midSix) true := capped _ _ _

#print axioms corners
#print axioms interior
#print axioms capped
#print axioms chosen
end Latch
