import Quadratic
import Field
namespace Energy
open Latch

abbrev Term := Int × Int × Int
def hinges (i : Int) : List Term :=
  [(42,-1,i-3200),(-56,1,i-6200),(56,1,3200),(-42,-1,6200)]
def coeff (l r : Int) (z t : Term) : Term :=
  let (a,b,c) := z
  let (v,s,k) := t
  if s*(l+r-2*k) > 0 then (a+v,b+v*(l-k),c+v*(l-k)*(l-k)) else (a,b,c)

def evaluate (z : Term) (u T : Int) := value z.1 z.2.1 z.2.2 u T
def termValue (t : Term) (x T : Int) := t.1*posSq (t.2.1*(x-t.2.2*T))

theorem hinge (s k l r x T : Int) (sg : s = 1 ∨ s = -1)
    (outside : k ≤ l ∨ r ≤ k) (hw : l < r) (hp : 0 < T)
    (lo : l*T ≤ x) (hi : x ≤ r*T) :
    posSq (s*(x-k*T)) =
      if s*(l+r-2*k) > 0 then (x-k*T)*(x-k*T) else 0 := by
  have a := fun h : k ≤ l => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)
  have b := fun h : r ≤ k => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)
  rcases outside with e|e
  · have := a e
    rcases sg with rfl|rfl
    · simp [posSq,Int.max_eq_right (show 0 ≤ x-k*T by omega),show 0 < l+r-2*k by omega]
    simp [posSq,Int.max_eq_left (show -(x-k*T) ≤ 0 by omega),show ¬0 < -(l+r-2*k) by omega]
  have := b e
  rcases sg with rfl|rfl
  · simp [posSq,Int.max_eq_left (show x-k*T ≤ 0 by omega),show ¬0 < l+r-2*k by omega]
  simp [posSq,Int.max_eq_right (show 0 ≤ -(x-k*T) by omega),show 0 < -(l+r-2*k) by omega]
  rw [Int.neg_mul_neg]

private theorem translate (a b c u v w T : Int) :
    value (a+v) (b+v*w) (c+v*w*w) u T =
    value a b c u T + v*((u+w*T)*(u+w*T)) := by
  unfold value
  rw [show 2*(b+v*w)=(b+v*w)+(b+v*w) by omega,show 2*b=b+b by omega]
  simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem coeffValue (l r x T : Int) (z t : Term)
    (sg : t.2.1 = 1 ∨ t.2.1 = -1) (outside : t.2.2 ≤ l ∨ r ≤ t.2.2)
    (hw : l < r) (hp : 0 < T) (lo : l*T ≤ x) (hi : x ≤ r*T) :
    evaluate (coeff l r z t) (x-l*T) T =
      evaluate z (x-l*T) T + termValue t x T := by
  obtain ⟨a,b,c⟩ := z
  obtain ⟨v,s,k⟩ := t
  simp only [evaluate,termValue,coeff,hinge s k l r x T sg outside hw hp lo hi]
  split
  · dsimp only
    rw [translate,show x-l*T+(l-k)*T=x-k*T by rw [Int.sub_mul]; omega]
  simp

def termsAt (x T : Int) : List Term → Int
  | [] => 0
  | t::ts => termValue t x T + termsAt x T ts

theorem foldValue (l r x T : Int) (z : Term) (ts : List Term)
    (valid : ∀ t ∈ ts, (t.2.1 = 1 ∨ t.2.1 = -1) ∧ (t.2.2 ≤ l ∨ r ≤ t.2.2))
    (hw : l < r) (hp : 0 < T) (lo : l*T ≤ x) (hi : x ≤ r*T) :
    evaluate (ts.foldl (coeff l r) z) (x-l*T) T =
      evaluate z (x-l*T) T + termsAt x T ts := by
  induction ts generalizing z with
  | nil => simp [termsAt]
  | cons t ts ih =>
    have e := valid t List.mem_cons_self
    rw [List.foldl_cons,ih _ (fun u h => valid u (List.mem_cons_of_mem _ h)),
      coeffValue l r x T z t e.1 e.2 hw hp lo hi,termsAt,Int.add_assoc]

theorem pieceBound (i l r x T : Int)
    (valid : ∀ t ∈ hinges i, (t.2.1 = 1 ∨ t.2.1 = -1) ∧ (t.2.2 ≤ l ∨ r ≤ t.2.2))
    (hw : l < r) (hp : 0 < T) (lo : l*T ≤ x) (hi : x ≤ r*T) :
    termsAt x T (hinges i) ≤ piece i l r*T*T := by
  let z := (hinges i).foldl (coeff l r) (0,0,0)
  have a : evaluate z (x-l*T) T = termsAt x T (hinges i) := by
    unfold z
    rw [foldValue _ _ _ _ _ _ valid hw hp lo hi]
    simp [evaluate,value]
  rw [← a]
  have b : piece i l r = upper z.1 z.2.1 z.2.2 (r-l) := by
    unfold piece upper z coeff hinges
    rfl
  rw [b]
  exact quadratic _ _ _ hp (by omega) (by omega) (by rw [Int.sub_mul]; omega)

#print axioms coeffValue
#print axioms pieceBound
end Energy
