import Sources
import Refinements
namespace Energy

variable {q : Units}
theorem wholeBox401 (s : Sources q) (t : Nat) (ht : 88651*q.F ≤ t) :
    (∀ i, 0 ≤ s.circuit.flow t i ∧ 5*s.circuit.flow t i ≤ q.U) ∧
    (∀ u, s.circuit.s u < 9360*q.w) :=
  ⟨s.holds t ht,below s.path⟩

theorem read401 (s : Sources q) (i : Bool) :
    5*s.circuit.flow (100000*q.F) i ≤ q.U :=
  ((wholeBox401 s _ (by omega)).1 i).2

def unequal (q : Units) : Sources q where
  a := fun _ => 3200*q.w
  b := fun _ => 3800*q.w
  links := fun i => if i then ⟨401,399,397⟩ else ⟨400,398,396⟩
  starts := fun i =>
    if i then ⟨19000*q.F,19000*q.F,19000*q.F⟩ else ⟨16000*q.F,16000*q.F,16000*q.F⟩
  boost := by intro; have := q.wp; omega
  restore := by intro; have := q.wp; omega
  link := by intro i; have := q.cp; cases i <;> simp [Cap.admissible] <;> omega
  timing := by intro i; cases i <;> simp [insideWindow,window] <;> omega

def baseline : Units := ⟨4000,1,1,by decide,by decide,by decide⟩

example (i : Bool) : 5*(unequal baseline).circuit.flow 400000000 i ≤ baseline.U :=
  read401 (unequal baseline) i

namespace Circuit

def currentSum (c : Circuit q) (t : Nat) (i : Bool) :=
  (List.range t).foldl (fun y j => y+c.current i (c.flow j)) 0

def error (c : Circuit q) (t : Nat) (i : Bool) :=
  c.currentSum t i - q.W*(c.flow t i-c.A t i*q.G)

theorem sumError (c : Circuit q) (t : Nat) (i : Bool) : 0 ≤ c.error t i ∧ c.error t i ≤ (t:Int)*q.W := by
  induction t with
  | zero => simp [error,currentSum,flow,c.start]
  | succ t ih =>
    let y := q.W*c.flow t i+c.current i (c.flow t)
    have eq : c.error (t+1) i = c.error t i + y%q.W := by
      have a := Int.emod_add_ediv y q.W
      have z : c.currentSum (t+1) i = c.currentSum t i+c.current i (c.flow t) := by
        unfold currentSum
        rw [List.range_succ,List.foldl_append]
        rfl
      unfold error
      rw [z,flow,Int.sub_mul]
      simp only [Int.mul_sub,Int.mul_add]
      unfold y at *
      omega
    have := Int.emod_nonneg y (Int.ne_of_gt q.positive)
    have := Int.emod_lt_of_pos y q.positive
    rw [eq,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega

end Circuit
#print axioms wholeBox401
#print axioms read401
#print axioms Circuit.sumError
end Energy
