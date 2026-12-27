import FaceCore

namespace Latch

-- U is the integer representation of 1 V. Signs include reverse flow.
def field (i : Bool) (U a b d g : Int) :=
  let drive := channel (g-a) (U-d)
  let restore := channel (U-g-b) d
  if i then 56*drive-42*restore else 42*drive-56*restore

theorem squareMono {x y : Int} (h : x ≤ y) : posSq x ≤ posSq y :=
  Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)

theorem channelMono {x y w : Int} (h : x ≤ y) (hw : 0 ≤ w) :
    channel x w ≤ channel y w := by
  unfold channel
  by_cases z : x ≤ 0
  · have := squareMono (show y-w ≤ y by omega)
    rw [show posSq x = 0 by simp [posSq,Int.max_eq_left z],
      show posSq (x-w) = 0 by simp [posSq,Int.max_eq_left (show x-w ≤ 0 by omega)]]
    omega
  by_cases u : y ≤ w
  · have := squareMono h
    rw [show posSq (x-w) = 0 by simp [posSq,Int.max_eq_left (show x-w ≤ 0 by omega)],
      show posSq (y-w) = 0 by simp [posSq,Int.max_eq_left (show y-w ≤ 0 by omega)]]
    omega
  have b : posSq x - posSq (x-w) ≤ 2*(y*w)-w*w := by
    by_cases k : w ≤ x
    · have := Int.mul_le_mul_of_nonneg_right h hw
      simp only [posSq,Int.max_eq_right (show 0 ≤ x by omega),
        Int.max_eq_right (show 0 ≤ x-w by omega),Int.sub_mul,Int.mul_sub,Int.mul_comm w x]
      omega
    have := Int.mul_le_mul_of_nonneg_right (show w ≤ y by omega) hw
    have t := squareMono (show x ≤ w by omega)
    simp only [posSq,Int.max_eq_right (show 0 ≤ x by omega),Int.max_eq_right hw,
      Int.max_eq_left (show x-w ≤ 0 by omega),Int.zero_mul] at t ⊢
    omega
  have r : posSq y - posSq (y-w) = 2*(y*w)-w*w := by
    simp only [posSq,Int.max_eq_right (show 0 ≤ y by omega),
      Int.max_eq_right (show 0 ≤ y-w by omega),Int.sub_mul,Int.mul_sub,Int.mul_comm w y]
    omega
  omega

theorem gateMono (i : Bool) {U d g h a b c e : Int} (l : 0 ≤ d) (u : d ≤ U)
    (gate : g ≤ h) (boost : c ≤ a) (restore : b ≤ e) :
    field i U a b d g ≤ field i U c e d h := by
  have := channelMono (show g-a ≤ h-c by omega) (show 0 ≤ U-d by omega)
  have := channelMono (show U-h-e ≤ U-g-b by omega) l
  cases i <;> simp [field] <;> omega

theorem ownMono (i : Bool) (U a b g : Int) {x y : Int} (lo : x ≤ y) :
    field i U a b y g ≤ field i U a b x g := by
  have := squareMono (show g-a-(U-x) ≤ g-a-(U-y) by omega)
  have := squareMono (show U-g-b-y ≤ U-g-b-x by omega)
  cases i <;> simp [field,channel] <;> omega

private theorem squareDiff {x y U : Int} (lo : x ≤ y) (hi : y ≤ 3*U) (p : 0 ≤ U) :
    posSq y-posSq x ≤ 6*U*(y-x) := by
  let a := max 0 y
  let b := max 0 x
  have t := Int.mul_le_mul (show a+b ≤ 6*U by unfold a b; omega)
    (show a-b ≤ y-x by unfold a b; omega)
    (show 0 ≤ a-b by unfold a b; omega) (show 0 ≤ 6*U by omega)
  rw [Int.add_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm b a] at t
  change a*a-b*b ≤ _
  omega

theorem ownControl (i : Bool) {U a b g x y : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (high : g ≤ 2*U) (hx : 0 ≤ x) (lo : x ≤ y) (hy : y ≤ 2*U) :
    field i U a b x g - field i U a b y g ≤ 588*U*(y-x) := by
  have d := squareDiff (x := g-a-(U-x)) (y := g-a-(U-y)) (U := U)
    (by omega) (by omega) (by omega)
  have r := squareDiff (x := U-g-b-y) (y := U-g-b-x) (U := U)
    (by omega) (by omega) (by omega)
  rw [show g-a-(U-y)-(g-a-(U-x)) = y-x by omega,Int.mul_assoc] at d
  rw [show U-g-b-x-(U-g-b-y)=y-x by omega,Int.mul_assoc] at r
  rw [Int.mul_assoc]
  cases i <;> simp [field,channel] <;> omega

theorem updatedMono (i : Bool) {U a b g x y W : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (high : g ≤ 2*U) (hx : 0 ≤ x) (lo : x ≤ y) (hy : y ≤ 2*U)
    (fine : 705600*U ≤ W) :
    W*x + 1200*field i U a b x g ≤ W*y + 1200*field i U a b y g := by
  have d := ownControl i ha hb hg high hx lo hy
  have t := Int.mul_le_mul_of_nonneg_right fine (show 0 ≤ y-x by omega)
  rw [Int.mul_assoc] at d
  rw [Int.mul_assoc,Int.mul_sub W] at t
  omega

theorem rails (i : Bool) {U : Int} (a b g : Int) (p : 0 ≤ U) :
    0 ≤ field i U a b 0 g ∧ field i U a b U g ≤ 0 := by
  have := squareMono (show g-a-U ≤ g-a by omega)
  have := squareMono (show U-g-b-U ≤ U-g-b by omega)
  cases i <;> simp [field,channel,Int.sub_self,Int.sub_zero] <;> omega

#print axioms channelMono
#print axioms gateMono
#print axioms ownMono
#print axioms updatedMono
#print axioms rails
end Latch
