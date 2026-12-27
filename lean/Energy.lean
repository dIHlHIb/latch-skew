import EnergyCore
import Strips0
import Strips800
import Strips1600
import Strips2400
import Strips3200
import Strips4000
import Strips4800
import Strips5600
import Strips6400
import Strips7200
import Strips8000
import Strips8800
namespace Energy

-- Large finite table of 9,360 strips, including 37,440 corner inequalities.
theorem strips : audit = ⟨true,8554343055774,44651⟩ := 
  finish (compose (compose (compose group0 (compose group800 group1600)) (compose group2400 (compose group3200 group4000))) (compose (compose group4800 (compose group5600 group6400)) (compose group7200 (compose group8000 group8800))))
#print axioms strips

def budget : Int := 142*3*4010*N*H

theorem barrier : audit.ok = true ∧ audit.area * 2000000 > budget ∧
    44000 + audit.fs = 88651 := by
  rw [strips]
  decide +kernel
#print axioms barrier

-- A trajectory is represented by its contact event and the first time from
-- which it stays in the holding region (in fs, rounded up). The two analytic
-- implications require the strip loss, integrated slope and settling arguments.
structure EnergyODE (hit : Prop) (settled : Int) : Prop where
  integrate : audit.ok = true → hit → audit.area * 2000000 ≤ budget
  decay : audit.ok = true → ¬hit → settled ≤ 44000 + audit.fs

theorem hold_401 {hit : Prop} {settled : Int} (ode : EnergyODE hit settled) :
    ¬hit ∧ settled ≤ 88651 := by
  obtain ⟨ok,b,t⟩ := barrier
  have no : ¬hit := fun h => (Int.not_le.mpr b) (ode.integrate ok h)
  exact ⟨no,t ▸ ode.decay ok no⟩
#print axioms hold_401

end Energy
