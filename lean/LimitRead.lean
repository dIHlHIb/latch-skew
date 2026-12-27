import Refinements
namespace Latch

def familyVertex (m : Nat)
    (θ : ∀ n, Parameters (vertexGrid m (n+1) (Nat.succ_pos n)).U 380 320) (n : Nat) :=
  corner (n+1) (Nat.succ_pos n) m (θ n)

def familyBox (θ : ∀ n, Parameters (jitterGrid (n+1) (Nat.succ_pos n)).U 321 379)
    (r : Nat → Links) (hr : ∀ n i, (r n i).within (16*(n+1))) (n : Nat) :=
  testBox (n+1) (Nat.succ_pos n) (θ n) (r n) (hr n)

theorem vertexLimits (m : Nat) (hm : m < 64)
    (θ : ∀ n, Parameters (vertexGrid m (n+1) (Nat.succ_pos n)).U 380 320) :
    (∃ v, Limit (familyVertex m θ) v) ∧
    ∀ v, Limit (familyVertex m θ) v → ∀ a b, 0 < b → 44*b ≤ a → small v a b := by
  refine ⟨limitExists _,?_⟩
  intro v h a b hb ha
  apply lowLimit _ h
  intro n i
  let q := vertexGrid m (n+1) (Nat.succ_pos n)
  have p : q.W ≤ q.B*q.B := by rw [precision q rfl]; exact Int.le_refl _
  apply holdAt m hm ((familyVertex m θ n).compensated p)
  apply later _ hb
  change 220*b ≤ a*5
  omega

theorem boxLimits (θ : ∀ n, Parameters (jitterGrid (n+1) (Nat.succ_pos n)).U 321 379)
    (r : Nat → Links) (hr : ∀ n i, (r n i).within (16*(n+1))) :
    (∃ v, Limit (familyBox θ r hr) v) ∧
    ∀ v, Limit (familyBox θ r hr) v → ∀ a b, 0 < b → 27528*b ≤ a*320 → large v a b := by
  refine ⟨limitExists _,?_⟩
  intro v h a b hb ha
  apply highLimit _ h
  intro n i
  let q := jitterGrid (n+1) (Nat.succ_pos n)
  have p : q.W ≤ q.B*q.B := by rw [precision q rfl]; exact Int.le_refl _
  apply flipAt ((familyBox θ r hr n).compensated p)
  exact later _ hb ha

theorem limitRead413 :
    (∀ m, m < 64 → ∀ θ, (∃ v, Limit (familyVertex m θ) v) ∧
      ∀ v, Limit (familyVertex m θ) v → small v 100 1) ∧
    (∀ θ r hr, (∃ v, Limit (familyBox θ r hr) v) ∧
      ∀ v, Limit (familyBox θ r hr) v → large v 100 1) := by
  constructor
  · intro m hm θ
    have h := vertexLimits m hm θ
    exact ⟨h.1,fun v e => h.2 v e _ _ (by decide) (by decide)⟩
  · intro θ r hr
    have h := boxLimits θ r hr
    exact ⟨h.1,fun v e => h.2 v e _ _ (by decide) (by decide)⟩

theorem opposite :
    ∃ v w, Limit (familyVertex 63 (fun _ => worst _)) v ∧
      Limit (fun n => insideRun (n+1) (Nat.succ_pos n)) w ∧
      small v 100 1 ∧ large w 100 1 ∧ v ≠ w := by
  have a := limitRead413.1 63 (by decide) (fun _ => worst _)
  have b := limitRead413.2 (fun _ => centre _) (fun n => centreOffsets (n+1))
    (fun n i => (inside (n+1) (Nat.succ_pos _) i).1)
  obtain ⟨v,hv⟩ := a.1
  obtain ⟨w,hw⟩ := b.1
  have l := a.2 v hv
  have g := b.2 w hw
  refine ⟨v,w,hv,hw,l,g,?_⟩
  intro e
  have := l false 10
  have := g false 10
  subst w
  omega

#print axioms vertexLimits
#print axioms boxLimits
#print axioms limitRead413
#print axioms opposite
end Latch
