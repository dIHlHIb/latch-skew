import Field
namespace Latch

theorem posSqScale (x B : Int) (h : 0 ≤ B) : posSq (B*x) = B*B*posSq x := by
  by_cases nx : 0 ≤ x
  · simp only [posSq,Int.max_eq_right nx,Int.max_eq_right (Int.mul_nonneg h nx)]
    ac_rfl
  have k := Int.mul_le_mul_of_nonneg_left (show x ≤ 0 by omega) h
  rw [Int.mul_zero] at k
  simp only [posSq,Int.max_eq_left k,Int.max_eq_left (show x ≤ 0 by omega),Int.zero_mul,Int.mul_zero]

theorem channelScale (x y B : Int) (h : 0 ≤ B) :
    channel (B*x) (B*y) = B*B*channel x y := by
  rw [channel,← Int.mul_sub,posSqScale x B h,posSqScale _ B h,channel,Int.mul_sub]

theorem fieldScale (i : Bool) (a b d g B : Int) (h : 0 ≤ B) :
    field i (B*V) (B*a) (B*b) (B*d) (B*g) = B*B*field i V a b d g := by
  unfold field
  rw [← Int.mul_sub,← Int.mul_sub,← Int.mul_sub,← Int.mul_sub,
      channelScale _ _ _ h,channelScale _ _ _ h]
  cases i <;> simp [Int.mul_sub,Int.mul_left_comm (B*B) 42,Int.mul_left_comm (B*B) 56]

def own (p : Setup) (u v : Pair) (i : Bool) :=
  if p.upper then min (coord u i) (coord v i) else max (coord u i) (coord v i)
def gate (p : Setup) (k : Nat) (u v : Pair) (i : Bool) :=
  if p.upper then max (coord u (!i)) (coord v (!i)) else
    max 0 (min (coord u (!i)) (coord v (!i)) - coord (p.forcing k).2 (!i))

theorem rhsScaled (p : Setup) (strength : p.strength=10) (k : Nat) (u v : Pair)
    (i : Bool) (B : Int) (h : 0 ≤ B) :
    B*B*rhs p k u v i =
      1200*field i (B*V) (B*coord p.boost i) (B*coord p.restore i)
        (B*own p u v i) (B*gate p k u v i) + coord (p.forcing k).1 i*(B*V)*(B*V) := by
  rw [fieldScale _ _ _ _ _ _ h]
  unfold rhs
  rw [strength,Int.mul_add,show (120:Int)*10=1200 by decide]
  congr 1
  · rw [Int.mul_left_comm]; rfl
  · ac_rfl

def sense (dir : Bool) (x y : Int) := if dir then x ≤ y else y ≤ x

def speed (p : Setup) (B T : Int) := 240000*(B*V)*p.m*T

theorem margin {p : Setup} (load : p.load=10) (strength : p.strength=10)
    {k : Nat} {u v : Pair} (ok : step p k u v = true) (i : Bool)
    {H T : Int} (hp : 0 < H) (tp : 0 < T) :
    let B := H*T
    let F := 1200*field i (B*V) (B*coord p.boost i) (B*coord p.restore i)
      (B*own p u v i) (B*gate p k u v i) + coord (p.forcing k).1 i*(B*V)*(B*V)
    sense p.upper (F + dir p*(B*B)) (speed p B T * (H*(coord v i - coord u i))) := by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at ok
  have pos : 0 < slack p k u v i := by cases i <;> omega
  let B := H*T
  have bp : 0 < B := Int.mul_pos hp tp
  have e : speed p B T * (H*(coord v i - coord u i)) =
      B*B*(unit p * (coord v i - coord u i)) := by
    unfold speed unit B
    rw [load,show (24000:Int)*10=240000 by decide]
    ac_rfl
  dsimp only
  rw [← rhsScaled p strength k u v i B (by omega),e]
  unfold slack dir at pos
  unfold sense dir
  change (if p.upper then B*B*rhs p k u v i + (if p.upper then 1 else -1)*(B*B) ≤ _
    else _ ≤ B*B*rhs p k u v i + (if p.upper then 1 else -1)*(B*B))
  have b := Int.le_of_lt (Int.mul_pos bp bp)
  cases h : p.upper <;> simp [h] at pos ⊢
  · have z := Int.mul_le_mul_of_nonneg_left (show unit p * (coord v i - coord u i)+1 ≤
        rhs p k u v i by omega) b
    rw [Int.mul_add,Int.mul_one] at z
    omega
  · have z := Int.mul_le_mul_of_nonneg_left (show rhs p k u v i + 1 ≤
        unit p * (coord v i - coord u i) by omega) b
    rw [Int.mul_add,Int.mul_one] at z
    omega

#print axioms fieldScale
#print axioms rhsScaled
#print axioms margin
end Latch
