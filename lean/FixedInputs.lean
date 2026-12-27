import Fractions
import Selected

namespace Latch
open Energy

def threshold (q : Units) (θ : Four) : Draws.Threshold q where
  a := fun i => 3200*q.w+(θ.a i).offset (600*q.w)
  b := fun i => 3200*q.w+(θ.b i).offset (600*q.w)
  boost := by
    intro i
    have := (θ.a i).bounds (m := 600*q.w) (by have := q.wp; omega)
    omega
  restore := by
    intro i
    have := (θ.b i).bounds (m := 600*q.w) (by have := q.wp; omega)
    omega

def linkCaps (q : Units) (c : Six) (i : Bool) : Cap :=
  ⟨(c.first i).offset (401*q.C),(c.second i).offset (401*q.C),(c.third i).offset (401*q.C)⟩

def launches401 (q : Units) (s : Six) (i : Bool) : Triple :=
  let a := if i then 2000 else 0
  let w := s.offsets (24000*q.F) i
  ⟨a*q.F+w.x,(a+4000)*q.F+w.y,(a+8000)*q.F+w.z⟩

theorem allowed (q : Units) (s : Six) (i : Bool) :
    insideWindow q.F i (launches401 q s i) := by
  have z := s.within (24000*q.F) i
  simp only [insideWindow,launches401,window,Triple.within,Nat.add_mul] at z ⊢
  omega

def sources401 (q : Units) (θ : Four) (c s : Six) : Sources q where
  a := (threshold q θ).a
  b := (threshold q θ).b
  links := linkCaps q c
  starts := launches401 q s
  boost := (threshold q θ).boost
  restore := (threshold q θ).restore
  link := by
    intro i
    have h : 0 ≤ 401*q.C := by have := q.cp; omega
    have a := (c.first i).bounds h
    have b := (c.second i).bounds h
    have z := (c.third i).bounds h
    exact ⟨a.1,a.2,b.1,b.2,z.1,z.2⟩
  timing := allowed q s

def mesh401 (n : Nat) : Units :=
  ⟨4000+n,(n:Int)+1,(n:Int)+1,by omega,by omega,by omega⟩

def adverseFour : Four := ⟨fun _ => Fraction.zero,fun _ => Fraction.one⟩
def midFour : Four := ⟨fun _ => Fraction.half,fun _ => Fraction.half⟩
def midSix : Six := ⟨fun _ => Fraction.half,fun _ => Fraction.half,fun _ => Fraction.half⟩
def maxSix : Six := ⟨fun _ => Fraction.one,fun _ => Fraction.one,fun _ => Fraction.one⟩

theorem halfOffsets (T : Nat) : midSix.offsets (16*T) = centreOffsets T := by
  funext i
  simp [midSix,Six.offsets,Fraction.half,Fraction.rational,centreOffsets,sameStart]
  omega

theorem halfLevels {p : Setup} (q : Grid p) (i : Bool) :
    (narrow q midFour).a i = (centre q).a i ∧ (narrow q midFour).b i = (centre q).b i := by
  have := q.bp
  simp only [narrow,midFour,centre,show 100000000*q.B=2*(50000000*q.B) by omega,
    Fraction.halfEven (50000000*q.B) (by omega)]
  omega

theorem peak (q : Units) (i : Bool) :
    linkCaps q maxSix i = ⟨401*q.C,401*q.C,401*q.C⟩ := by
  have := q.cp
  simp [linkCaps,maxSix,Fraction.one,Fraction.rational,Fraction.offset,
    Int.toNat_of_nonneg (show 0 ≤ 401*q.C by omega)]

#print axioms sources401
#print axioms halfOffsets
#print axioms halfLevels
#print axioms peak
end Latch
