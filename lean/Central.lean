import Faces
import Read
import Integral
import Round
namespace Latch

def centreStarts : Links := fun i => sameStart ((if i then 19 else 16)*1280)

theorem matchesAligned : Matches (aligned 1280 true 413) centreStarts := by
  intro k i
  cases i <;> simp [aligned,coord,coefficient,centreStarts,sameStart,Triple.rate,width] <;> omega

def centreGrid (T : Nat) (ht : 0 < T) :=
  mesh (aligned 1280 true 413) T ht (by decide) rfl rfl

def central (T : Nat) (ht : 0 < T) (θ : Parameters (centreGrid T ht).U 380 320) :=
  upperInput (general (centreGrid T ht) rfl rfl rfl θ) rfl rfl centreStarts matchesAligned

theorem lead413 (T : Nat) (ht : 0 < T) (θ : Parameters (centreGrid T ht).U 380 320) :
    let q := centreGrid T ht
    let x := (central T ht θ).solution (35840*T)
    q.B*3658015900 ≤ q.U - x false - x true := by
  let q := centreGrid T ht
  let y := (central T ht θ).compensated (by rw [precision q rfl]; exact Int.le_refl _)
  obtain ⟨w,h,b⟩ := reach y checkedOrder
  have e (i : Bool) : (central T ht θ).solution (35840*T) i ≤ q.B*coord w i :=
    Int.le_trans (y.valid _ i).2.2 (h i)
  simp only [lead,decide_eq_true_eq] at b
  have a := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt q.bp)
  rw [Int.mul_sub,Int.mul_sub] at a
  have l := e false
  have r := e true
  simp only [coord,↓reduceIte,Bool.false_eq_true] at l r
  change q.B*3658015900 ≤ q.B*V - _ - _
  omega

example :
    let q := centreGrid 1 (by decide)
    let x := (central 1 (by decide) (worst q)).solution 35840
    q.B*3658015900 ≤ q.U - x false - x true :=
  lead413 1 (by decide) (worst _)

#print axioms lead413
end Latch
