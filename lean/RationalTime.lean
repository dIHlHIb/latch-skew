import CurrentSum
import LimitRead
namespace Latch

theorem vertexIntegral (m : Nat)
    (θ : ∀ n, Parameters (vertexGrid m (n+1) (Nat.succ_pos n)).U 380 320)
    {v : Query → Nat} (l : Limit (familyVertex m θ) v) :
    IntegralLimit (familyVertex m θ) v := by
  refine integralLimit _ (fun _ => rfl) ?_ ?_ l
  · intro n
    exact suppliedRates _ (expand (starts m) (n+1)) rfl
  · intro n; change n ≤ 5*(n+1); omega

theorem boxIntegral (θ : ∀ n, Parameters (jitterGrid (n+1) (Nat.succ_pos n)).U 321 379)
    (r : Nat → Links) (hr : ∀ n i, (r n i).within (16*(n+1)))
    {v : Query → Nat} (l : Limit (familyBox θ r hr) v) :
    IntegralLimit (familyBox θ r hr) v := by
  refine integralLimit _ (fun _ => rfl) ?_ ?_ l
  · intro n
    exact suppliedRates _ (launches (r n) (n+1)) rfl
  · intro n; change n ≤ 320*(n+1); omega

theorem rationalTime413 :
    (∀ m, m < 64 → ∀ θ, (∃ v, IntegralLimit (familyVertex m θ) v) ∧
      ∀ v, Limit (familyVertex m θ) v → ∀ a b, 0 < b → 44*b ≤ a → small v a b) ∧
    (∀ θ r hr, (∃ v, IntegralLimit (familyBox θ r hr) v) ∧
      ∀ v, Limit (familyBox θ r hr) v → ∀ a b, 0 < b → 27528*b ≤ a*320 → large v a b) := by
  constructor
  · intro m hm θ
    have z := vertexLimits m hm θ
    obtain ⟨v,h⟩ := z.1
    exact ⟨⟨v,vertexIntegral m θ h⟩,z.2⟩
  · intro θ r hr
    have z := boxLimits θ r hr
    obtain ⟨v,h⟩ := z.1
    exact ⟨⟨v,boxIntegral θ r hr h⟩,z.2⟩

theorem examples413 :
    ∃ v w, IntegralLimit (familyVertex 63 (fun _ => worst _)) v ∧
      IntegralLimit (fun n => insideRun (n+1) (Nat.succ_pos n)) w ∧
      small v 100 1 ∧ large w 100 1 ∧ v ≠ w := by
  obtain ⟨v,w,hv,hw,l,g,e⟩ := opposite
  exact ⟨v,w,vertexIntegral _ _ hv,
    boxIntegral (fun _ => centre _) (fun n => centreOffsets (n+1))
      (fun n i => (inside (n+1) (Nat.succ_pos _) i).1) hw,l,g,e⟩

#print axioms vertexIntegral
#print axioms boxIntegral
#print axioms rationalTime413
#print axioms examples413
end Latch
