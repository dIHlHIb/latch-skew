import Corners
import Jitter
import Order

namespace Latch

-- Large finite tables, 64*220 + 27528 + 35840 slab comparisons.
theorem tables :
    ((List.range 64).all fun mask => check (vertex mask 5) 220 holds) = true ∧
    check jitter 27528 flips = true ∧
    check (aligned 1280 true 413) 35840 lead = true := by
  exact ⟨List.all_eq_true.mpr (fun m h => allMasks m (List.mem_range.mp h)),
    checkedJitter,checkedOrder⟩
#print axioms tables

theorem corner_hold (mask : Nat) (hm : mask < 64) (d : Nat → Pair)
    (ode : ODEstep (vertex mask 5) d) (nn : ∀ k, 0 ≤ (d k).1 ∧ 0 ≤ (d k).2)
    (start : d 0 = (0,0)) : (d 220).1 ≤ V/5 ∧ (d 220).2 ≤ V/5 := by
  have ok := List.all_eq_true.mp tables.1 mask (List.mem_range.mpr hm)
  obtain ⟨w,hb,hw⟩ := check_sound ode nn start ok
  change (d 220).1 ≤ w.1 ∧ (d 220).2 ≤ w.2 at hb
  simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at hw
  omega
#print axioms corner_hold

theorem jitter_flip (d : Nat → Pair) (ode : ODEstep jitter d)
    (nn : ∀ k, 0 ≤ (d k).1 ∧ 0 ≤ (d k).2) (start : d 0 = (0,0)) :
    4*V/5 ≤ (d 27528).1 ∧ 4*V/5 ≤ (d 27528).2 := by
  obtain ⟨w,hb,hw⟩ := check_sound ode nn start tables.2.1
  change w.1 ≤ (d 27528).1 ∧ w.2 ≤ (d 27528).2 at hb
  simp only [flips, Bool.and_eq_true, decide_eq_true_eq] at hw
  omega
#print axioms jitter_flip

theorem order_at_28 (d : Nat → Pair) (ode : ODEstep (aligned 1280 true 413) d)
    (nn : ∀ k, 0 ≤ (d k).1 ∧ 0 ≤ (d k).2) (start : d 0 = (0,0)) :
    V - (d 35840).1 - (d 35840).2 ≥ 3658015900 := by
  obtain ⟨w,hb,hw⟩ := check_sound ode nn start tables.2.2
  change (d 35840).1 ≤ w.1 ∧ (d 35840).2 ≤ w.2 at hb
  simp only [lead, decide_eq_true_eq] at hw
  omega
#print axioms order_at_28

end Latch
