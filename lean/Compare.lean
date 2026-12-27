import Scale
namespace Latch

-- One step on a finer grid. D is corrected progress, d its physical value.
theorem upperUpdate (i : Bool) {U a b c e d g r s l l' W f z : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (boost : c ≤ a) (restore : b ≤ e)
    (hx : 0 ≤ d) (hg : 0 ≤ g) (high : g ≤ 2*U) (start : d ≤ l)
    (level : l ≤ U) (self : r ≤ l) (gate : g ≤ s) (fine : 705600*U ≤ W)
    (pos : 0 < W)
    (slope : 1200*field i U c e r s + f ≤ W*(l'-l))
    (ode : W*(z-d) ≤ 1200*field i U a b d g + f) : z ≤ l' := by
  have p := updatedMono i ha hb hg high hx start (by omega) fine
  have q := gateMono i (by omega : 0 ≤ l) level gate boost restore
  have t := ownMono i U c e s self
  rw [Int.mul_sub] at slope ode
  apply Int.le_of_mul_le_mul_left _ pos
  omega

theorem lowerUpdate (i : Bool) {U a b c e d g D r s l l' W f z : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (boost : a ≤ c) (restore : e ≤ b)
    (height : d ≤ 2*U) (hg : 0 ≤ g) (high : g ≤ 2*U)
    (shift : d ≤ D) (start : l ≤ D) (target : 0 ≤ z)
    (level : r ≤ U) (self : l ≤ r) (next : l' ≤ r) (gate : s ≤ g)
    (fine : 705600*U ≤ W) (pos : 0 < W)
    (slope : W*(l'-l) ≤ 1200*field i U c e r s + f)
    (ode : 1200*field i U a b d g + f ≤ W*(z-D)) : l' ≤ z := by
  by_cases t : l' ≤ 0
  · omega
  let x := max 0 l
  have xp : 0 ≤ x := by unfold x; omega
  have xu : x ≤ r := by unfold x; omega
  have q := gateMono i xp (show x ≤ U by omega) gate boost restore
  have m := ownMono i U c e s xu
  rw [Int.mul_sub] at slope ode
  apply Int.le_of_mul_le_mul_left _ pos
  by_cases h : x ≤ d
  · have p := updatedMono i ha hb hg high xp h height fine
    have := Int.mul_le_mul_of_nonneg_left (show l ≤ x by unfold x; omega) (Int.le_of_lt pos)
    have := Int.mul_le_mul_of_nonneg_left shift (Int.le_of_lt pos)
    omega
  have := ownMono i U a b g (show d ≤ x by omega)
  have := Int.mul_le_mul_of_nonneg_left start (Int.le_of_lt pos)
  omega

#print axioms upperUpdate
#print axioms lowerUpdate
end Latch
