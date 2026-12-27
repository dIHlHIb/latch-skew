import Traverse
namespace Energy

-- This is the necessary strip-traversal condition for a hit, expressed
-- without reference to an integrated potential or a terminal time bound.
def reaches (a b : Cap) (C : Int) :=
  ∃ x : Crossing C, total x.u stripsList ≤ a.available ∧ total x.v stripsList ≤ b.available

theorem excluded {C : Int} (pos : 0 < C) (a b : Cap)
    (ha : a.admissible C) (hb : b.admissible C) : ¬ reaches a b C := by
  rintro ⟨x,u,v⟩
  exact (Int.not_le.mpr barrier.2.1) (integrate pos a b ha hb x u v)

theorem fromStrips {C : Int} (pos : 0 < C) (a b : Cap)
    (ha : a.admissible C) (hb : b.admissible C)
    {hit : Prop} {s : Int} (up : hit → reaches a b C)
    (down : ¬hit → Nonempty (Decay C s)) : EnergyODE hit s := by
  constructor
  · intro _ h
    obtain ⟨x,u,v⟩ := up h
    exact integrate pos a b ha hb x u v
  · intro _ h
    obtain ⟨x⟩ := down h
    exact settle pos x

theorem strips401 {C : Int} (pos : 0 < C) (a b : Cap)
    (ha : a.admissible C) (hb : b.admissible C)
    {hit : Prop} {s : Int} (up : hit → reaches a b C)
    (down : ¬hit → Nonempty (Decay C s)) : ¬hit ∧ s ≤ 88651 :=
  hold_401 (fromStrips pos a b ha hb up down)

def noStimulus : Decay 1 44000 := by
  refine ⟨fun _ => 0,fun _ _ => rfl,fun _ _ => Int.le_refl _,?_,?_⟩
  · intro j _ _
    rw [Int.mul_zero]
    decide
  · have z (l : List Nat) : total (fun _ => 0) l = 0 := by
      induction l with
      | nil => rfl
      | cons j l ih => simp [total,ih]
    rw [z]
    decide

example : ¬False ∧ (44000:Int) ≤ 88651 :=
  strips401 (C := 1) (by decide) ⟨0,0,0⟩ ⟨0,0,0⟩ (by unfold Cap.admissible; decide +kernel) (by unfold Cap.admissible; decide +kernel)
    False.elim (fun _ => ⟨noStimulus⟩)

example : ¬ reaches ⟨401,400,399⟩ ⟨398,397,396⟩ 1 :=
  excluded (by decide) _ _ (by unfold Cap.admissible; decide +kernel) (by unfold Cap.admissible; decide +kernel)

#print axioms excluded
#print axioms fromStrips
#print axioms strips401
end Energy
