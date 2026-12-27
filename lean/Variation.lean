import Refinements
namespace Latch
variable {p : Setup} {q : Grid p}

theorem sqBound {x U : Int} (xp : x ≤ 3*U) (p : 0 ≤ U) :
    0 ≤ posSq x ∧ posSq x ≤ 9*(U*U) := by
  have e := squareMono xp
  rw [show posSq (3*U) = 9*(U*U) by
    unfold posSq
    rw [Int.max_eq_right (by omega),show (9:Int)=3*3 by decide]
    ac_rfl] at e
  exact ⟨Int.mul_nonneg (by omega) (by omega),e⟩

theorem channelBound {x w U : Int} (hx : x ≤ 2*U) (hw : -U ≤ w) (p : 0 ≤ U) :
    -(9*(U*U)) ≤ channel x w ∧ channel x w ≤ 9*(U*U) := by
  have := sqBound (x := x) (by omega) p
  have := sqBound (x := x-w) (by omega) p
  unfold channel; omega

theorem forceBound (r : Input q) (i : Bool) (t : Nat) :
    -(1058400*(q.U*q.U)) ≤ r.force (r.solution t) i ∧
    r.force (r.solution t) i ≤ 1058400*(q.U*q.U) := by
  have := r.range t i
  have := r.range t (!i)
  have := r.bound t i
  have := r.bound t (!i)
  have := (r.boost i).1
  have := (r.restore i).1
  have p := Int.le_of_lt q.up
  have := channelBound (x := r.solution t (!i)-r.a i) (w := q.U-r.solution t i) (by omega) (by omega) p
  have := channelBound (x := q.U-r.solution t (!i)-r.b i) (w := r.solution t i) (by omega) (by omega) p
  cases i <;> simp [Input.force,field] at * <;> omega

def boundedRates (r : Input q) := ∀ t i, r.A (t+1) i-r.A t i ≤ 74340*(V*V)

theorem suppliedRates (r : Input q) (s : Links) (h : r.A = supply q s) : boundedRates r := by
  intro t i
  have step (a L : Nat) : ramp a L (t+1) - ramp a L t ≤ 1 := by unfold ramp; omega
  let L := width i * p.m * q.T
  have e : (s i).sum L (t+1) - (s i).sum L t ≤ 3 := by
    have := step (s i).x L
    have := step (s i).y L
    have := step (s i).z L
    unfold Triple.sum
    omega
  rw [h]
  unfold supply
  rw [← Int.sub_mul,← Int.mul_sub]
  apply Int.mul_le_mul_of_nonneg_right _ (by decide)
  unfold L at e
  cases i <;> simp [coefficient] <;> omega

def R : Int := 240000*(V*V)

theorem unitEq (q : Grid p) (h : q.H = 240000*V*p.m) :
    q.U = R*((p.m*q.T:Nat):Int) := by
  unfold Grid.U Grid.B R
  rw [h,Int.natCast_mul]
  ac_rfl

theorem changeBound (r : Input q) (h : q.H = 240000*V*p.m) (rate : boundedRates r)
    (t : Nat) (i : Bool) :
    -(5*R) ≤ r.solution (t+1) i-r.solution t i ∧
    r.solution (t+1) i-r.solution t i ≤ 5*R := by
  have f := forceBound r i t
  have e : q.U*q.U = q.W*(V*V) := by
    unfold Grid.U
    rw [precision q h]
    ac_rfl
  rw [e] at f
  have a := r.discrepancy t i
  have b := r.discrepancy (t+1) i
  have j : r.primitive (t+1) i = r.primitive t i + r.force (r.solution t) i := rfl
  have s := Int.mul_le_mul_of_nonneg_left (rate t i) (Int.le_of_lt q.wp)
  have z := Int.mul_le_mul_of_nonneg_left (r.mono t i) (Int.le_of_lt q.wp)
  have := q.wp
  simp only [Int.mul_sub,V] at a b s f
  constructor <;> apply Int.le_of_mul_le_mul_left _ q.wp <;>
    simp only [R,V,Int.mul_sub,Int.mul_neg] <;> omega

theorem variation (r : Input q) (h : q.H = 240000*V*p.m) (rate : boundedRates r)
    (a b : Nat) (hab : a ≤ b) (i : Bool) :
    -(5*R)*((b:Int)-a) ≤ r.solution b i-r.solution a i ∧
    r.solution b i-r.solution a i ≤ 5*R*((b:Int)-a) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have := changeBound r h rate (a+d) i
    rw [← Nat.add_assoc,Int.ofNat_succ,show (↑(a+d)+1-(a:Int))=↑(a+d)-(a:Int)+1 by omega,
      Int.mul_add,Int.mul_add,Int.mul_one,Int.mul_one]
    omega

#print axioms forceBound
#print axioms suppliedRates
#print axioms changeBound
#print axioms variation
end Latch
