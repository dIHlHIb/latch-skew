import Box
import Vertices
namespace Latch

-- The parameters are in units of 1/U volt.
def interval (U lo hi x : Int) := lo*U ≤ 1000*x ∧ 1000*x ≤ hi*U

structure Parameters (U : Int) (lo hi : Int) where
  a : Bool → Int
  b : Bool → Int
  drive : ∀ i, interval U 320 lo (a i)
  restore : ∀ i, interval U hi 380 (b i)

def general {p : Setup} (q : Grid p) (up : p.upper = true)
    (a : p.boost = (mv 320,mv 320)) (b : p.restore = (mv 380,mv 380))
    (θ : Parameters q.U 380 320) : Thresholds q where
  a := θ.a
  b := θ.b
  boost := by
    intro i
    have := θ.drive i
    have := q.bp
    cases i <;> simp [a,up,sense,coord,interval,Grid.U,mv,V] at * <;> omega
  restore := by
    intro i
    have := θ.restore i
    have := q.bp
    cases i <;> simp [b,up,sense,coord,interval,Grid.U,mv,V] at * <;> omega

def adverseBox (q : Grid jitter) (θ : Parameters q.U 321 379) : Thresholds q where
  a := θ.a
  b := θ.b
  boost := by
    intro i
    have := θ.drive i
    have := q.bp
    cases i <;> simp [jitter,sense,coord,interval,Grid.U,mv,V] at * <;> omega
  restore := by
    intro i
    have := θ.restore i
    have := q.bp
    cases i <;> simp [jitter,sense,coord,interval,Grid.U,mv,V] at * <;> omega

def centre {p : Setup} (q : Grid p) : Parameters q.U 321 379 where
  a := fun _ => q.B*32050000000
  b := fun _ => q.B*37950000000
  drive := by intro i; have := q.bp; simp only [interval,Grid.U,V]; omega
  restore := by intro i; have := q.bp; simp only [interval,Grid.U,V]; omega

def centreOffsets (T : Nat) : Links := fun _ => sameStart (8*T)

theorem inside (T : Nat) (ht : 0 < T) (i : Bool) :
    (centreOffsets T i).within (16*T) ∧
    0 < 8*T ∧ 8*T < 16*T ∧
    let q := jitterGrid T ht
    320*q.U < 1000*(centre q).a i ∧ 1000*(centre q).a i < 321*q.U ∧
    379*q.U < 1000*(centre q).b i ∧ 1000*(centre q).b i < 380*q.U := by
  have := (jitterGrid T ht).bp
  simp only [centreOffsets,sameStart,Triple.within,centre,Grid.U,V]
  omega

def corner (T : Nat) (ht : 0 < T) (m : Nat) (θ : Parameters (vertexGrid m T ht).U 380 320) :=
  atVertex m T ht (general _ rfl rfl rfl θ)
def testBox (T : Nat) (ht : 0 < T) (θ : Parameters (jitterGrid T ht).U 321 379)
    (r : Links) (hr : ∀ i, (r i).within (16*T)) :=
  inBox T ht (adverseBox _ θ) r hr

theorem vertices413 (T : Nat) (ht : 0 < T) (m : Nat) (hm : m < 64)
    (θ : Parameters (vertexGrid m T ht).U 380 320)
    (k : Nat) (hk : 220 ≤ k) (i : Bool) :
    5 * (corner T ht m θ).euler (k*T) i ≤ (vertexGrid m T ht).U :=
  allVertices m T hm ht (general _ rfl rfl rfl θ) k hk i

theorem box413 (ok : check jitter 27528 flips = true)
    (T : Nat) (ht : 0 < T) (θ : Parameters (jitterGrid T ht).U 321 379)
    (r : Links) (hr : ∀ i, (r i).within (16*T))
    (k : Nat) (hk : 27528 ≤ k) (i : Bool) :
    4*(jitterGrid T ht).U ≤ 5 * (testBox T ht θ r hr).euler (k*T) i := by
  have h := invert ok ((testBox T ht θ r hr).run (by rw [precision (jitterGrid T ht) rfl]; exact Int.le_refl _)) k hk i
  change (jitterGrid T ht).B*(4*V/5) ≤ (testBox T ht θ r hr).euler (k*T) i at h
  unfold Grid.U
  simp [V] at h ⊢
  omega

#print axioms inside
#print axioms vertices413
#print axioms box413
end Latch
