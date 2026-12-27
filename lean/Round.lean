import Slab
namespace Latch
variable {p : Setup} {q : Grid p}

def rounded (upper : Bool) (B d : Int) :=
  if upper then -((-d)/B) else d/B

theorem roundSense (u : Bool) (B d z : Int) (bp : 0 < B) :
    sense u (rounded u B d) z ↔ sense u d (B*z) := by
  cases u <;> simp [rounded,sense]
  · rw [Int.le_ediv_iff_mul_le bp,Int.mul_comm]
  · have := Int.le_ediv_iff_mul_le (a := -z) (b := -d) bp
    rw [Int.neg_mul,Int.mul_comm z B] at this
    omega

def samples (x : Motion q) (k : Nat) : Pair :=
  (rounded p.upper q.B (x.D (k*q.T) false),rounded p.upper q.B (x.D (k*q.T) true))

theorem roundedBand (x : Motion q) (k : Nat) (v : Pair) :
    Band p (samples x k) v ↔ x.bound k v := by
  have c : Band p (samples x k) v ↔
      ∀ i, sense p.upper (rounded p.upper q.B (x.D (k*q.T) i)) (coord v i) := by
    cases h : p.upper <;> simp [samples,Band,coord,sense,h,Bool.forall_bool]
  rw [c]
  exact forall_congr' (fun _ => roundSense _ _ _ _ q.bp)

theorem odeStep (x : Motion q) : ODEstep p (samples x) := by
  intro k u v start hu hv fail
  by_cases h : slack p k u v false ≤ 0
  · exact ⟨false,h⟩
  by_cases l : slack p k u v true ≤ 0
  · exact ⟨true,l⟩
  have stepOk : step p k u v = true := by
    simp only [step,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨hu,hv⟩,by omega⟩,by omega⟩
  exact False.elim (fail ((roundedBand x _ _).mpr
    (slab x stepOk ((roundedBand x _ _).mp start))))

theorem sampleData (x : Motion q) : samples x 0 = (0,0) ∧
    ∀ k, 0 ≤ (samples x k).1 ∧ 0 ≤ (samples x k).2 := by
  constructor
  · simp [samples,x.initial,rounded]
  have pos (k : Nat) (i : Bool) : 0 ≤ rounded p.upper q.B (x.D (k*q.T) i) := by
    let d := x.D (k*q.T) i
    have hz : 0 ≤ d := Int.le_trans (x.valid (k*q.T) i).1 (x.valid (k*q.T) i).2.2
    have a : -d/q.B < 1 := by
      rw [Int.ediv_lt_iff_lt_mul q.bp,Int.one_mul]
      have := q.bp
      omega
    have b := Int.ediv_nonneg hz (Int.le_of_lt q.bp)
    change 0 ≤ rounded p.upper q.B d
    unfold rounded
    split <;> omega
  exact fun k => ⟨pos k false,pos k true⟩

#print axioms roundedBand
#print axioms odeStep
#print axioms sampleData
end Latch
