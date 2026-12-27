import Words
import Sources
namespace Draws
open Latch Energy

-- The actual launch is rounded down to one fine tick.
def launch (F word base : Nat) := base*F + 24000*word*F/4294967296

theorem launchTime (F word base : Nat) (h : word < 4294967296) :
    window F base (launch F word base) := by
  have e := Nat.mul_le_mul_right F (show 24000*word ≤ 24000*4294967296 by omega)
  unfold window launch
  rw [Nat.add_mul]
  omega

theorem launchBounds (F word base : Nat) :
    on word base*F ≤ launch F word base ∧ launch F word base ≤ (on word base+1)*F := by
  have l : (24000*word/4294967296)*4294967296 ≤ 24000*word := Nat.div_mul_le_self _ _
  have g := Nat.mul_le_mul_right F l
  have h := Nat.mul_le_mul_right F (show 24000*word ≤ (24000*word/4294967296+1)*4294967296 by omega)
  rw [Nat.mul_right_comm _ 4294967296] at g h
  unfold on launch
  simp only [Nat.add_mul,Nat.one_mul] at h ⊢
  omega

def delta (F word base len j : Nat) :=
  ramp (launch F word base) (len*F) (j+1) - ramp (launch F word base) (len*F) j

theorem activeBound {F t u j : Nat} (l : t*F ≤ j) (h : j < u*F)
    (word base len : Nat) :
    delta F word base len j ≤ (covers t u (on word base) len:Int) := by
  have z := launchBounds F word base
  unfold delta ramp covers
  split
  · omega
  rename_i e
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  by_cases a : u ≤ on word base
  · have := Nat.mul_le_mul_right F a
    omega
  have b := Nat.mul_le_mul_right F (show on word base+len+1 ≤ t by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at b
  rw [Nat.add_mul _ 1,Nat.one_mul] at z
  omega

def times (F : Nat) (s : Starts) (i : Bool) : Triple :=
  if i then ⟨launch F s.d 2000,launch F s.e 6000,launch F s.f 10000⟩
  else ⟨launch F s.a 0,launch F s.b 4000,launch F s.c 8000⟩

theorem timeOK (F : Nat) {s : Starts} (h : Bounded s) (i : Bool) : insideWindow F i (times F s i) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  cases i
  · exact ⟨launchTime _ _ _ a,launchTime _ _ _ b,launchTime _ _ _ c⟩
  · exact ⟨launchTime _ _ _ d,launchTime _ _ _ e,launchTime _ _ _ f⟩

def charge (s : Starts) (F t : Nat) (i : Bool) :=
  factor i * 413 * (times F s i).sum (duration i*F) t

theorem driveBound (s : Starts) {F t u j : Nat} (l : t*F ≤ j) (h : j < u*F) :
    charge s F (j+1) false-charge s F j false +
      (charge s F (j+1) true-charge s F j true) ≤ (count s t u:Int)*413000000000 := by
  have a := activeBound l h s.a 0 12000
  have b := activeBound l h s.b 4000 12000
  have c := activeBound l h s.c 8000 12000
  have d := activeBound l h s.d 2000 2000
  have e := activeBound l h s.e 6000 2000
  have f := activeBound l h s.f 10000 2000
  simp [delta,charge,count,times,Triple.sum,duration,factor,N] at a b c d e f ⊢
  omega

theorem covered (t u a l : Nat) : covers t u a l ≤ 1 := by unfold covers; split <;> decide
theorem rateCap (s : Starts) (t u : Nat) : count s t u ≤ 21 := by
  have := covered t u (on s.a 0) 12000
  have := covered t u (on s.b 4000) 12000
  have := covered t u (on s.c 8000) 12000
  have := covered t u (on s.d 2000) 2000
  have := covered t u (on s.e 6000) 2000
  have := covered t u (on s.f 10000) 2000
  unfold count
  omega

#print axioms launchBounds
#print axioms timeOK
#print axioms driveBound
end Draws
