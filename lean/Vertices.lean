import Drives
import Stop

namespace Latch

def starts (mask : Nat) : Links :=
  let f := fun (j a : Nat) => (a + if mask.testBit j then 24 else 0)*5
  fun i => if i then ⟨f 3 2,f 4 6,f 5 10⟩ else ⟨f 0 0,f 1 4,f 2 8⟩

theorem matchesVertex (m : Nat) : Matches (vertex m 5) (starts m) := by
  intro k i; cases i <;> rfl

def upperInput {p : Setup} {q : Grid p} (θ : Thresholds q)
    (h : q.H = 240000*V*p.m) (hu : p.upper = true) (s : Links) (e : Matches p s) : Input q :=
  fromRamps θ h s (expand s q.T) e (fun _ _ => Int.le_refl _) (by simp [hu])

def vertexGrid (m T : Nat) (ht : 0 < T) := mesh (vertex m 5) T ht (by change 3 ≤ 5; decide) rfl rfl

def atVertex (m T : Nat) (ht : 0 < T) (θ : Thresholds (vertexGrid m T ht)) :=
  upperInput θ rfl rfl (starts m) (matchesVertex m)

theorem allVertices (m T : Nat) (hm : m < 64) (ht : 0 < T)
    (θ : Thresholds (vertexGrid m T ht)) (k : Nat) (hk : 220 ≤ k) (i : Bool) :
    5 * (atVertex m T ht θ).euler (k*T) i ≤ (vertexGrid m T ht).U := by
  have h := retain m hm ((atVertex m T ht θ).run (by rw [precision (vertexGrid m T ht) rfl]; exact Int.le_refl _)) k hk i
  change (atVertex m T ht θ).euler (k*T) i ≤ (vertexGrid m T ht).B*(V/5) at h
  unfold Grid.U
  simp only [V] at h ⊢
  omega

#print axioms matchesVertex
#print axioms atVertex
#print axioms allVertices
end Latch
