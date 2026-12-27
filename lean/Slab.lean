import Lines
namespace Latch

variable {p : Setup}

-- d is physical progress. D compensates for the difference between
-- the envelope and the actual cumulative injection.
structure Motion (q : Grid p) where
  a : Bool → Int
  b : Bool → Int
  d : Nat → Bool → Int
  D : Nat → Bool → Int
  initial : ∀ i, D 0 i = 0
  valid : ∀ t i, 0 ≤ d t i ∧ d t i ≤ 2*q.U ∧ d t i ≤ D t i
  boost : ∀ i, 0 ≤ a i ∧ sense p.upper (q.B*coord p.boost i) (a i)
  restore : ∀ i, 0 ≤ b i ∧ sense p.upper (b i) (q.B*coord p.restore i)
  gap : ∀ k n, n < q.T → ∀ i, let t := k*q.T+n
    if p.upper then D t i = d t i else D t i - d t i ≤ q.B*coord (p.forcing k).2 i
  law : ∀ k n, n < q.T → ∀ i, let t := k*q.T+n
    sense p.upper (q.W*(D (t+1) i - D t i))
      (1200*field i q.U (a i) (b i) (d t i) (d t (!i)) +
        (coord (p.forcing k).1 i*q.U*q.U + dir p*(q.B*q.B)))

variable {q : Grid p}
def Motion.bound (x : Motion q) (k : Nat) (u : Pair) :=
  ∀ i, sense p.upper (x.D (k*q.T) i) (q.B*coord u i)

theorem capLine {u v : Pair} {k : Nat} (ok : step p k u v = true)
    (q : Grid p) (i : Bool) : q.B*max (coord u i) (coord v i) ≤ q.U := by
  apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt q.bp)
  simp only [step,legal,Bool.and_eq_true,decide_eq_true_eq] at ok
  cases i <;> simp [coord] <;> omega

theorem substep (x : Motion q) {k n : Nat} {u v : Pair}
    (ok : step p k u v = true) (hn : n < q.T)
    (start : ∀ i, sense p.upper (x.D (k*q.T+n) i) (line q (coord u i) (coord v i) n))
    (i : Bool) :
    sense p.upper (x.D (k*q.T+(n+1)) i) (line q (coord u i) (coord v i) (n+1)) := by
  let t := k*q.T+n
  let L := fun (i : Bool) => line q (coord u i) (coord v i)
  let f := coord (p.forcing k).1 i*q.U*q.U + dir p*(q.B*q.B)
  have sl : sense p.upper
      (1200*field i q.U (q.B*coord p.boost i) (q.B*coord p.restore i)
        (q.B*own p u v i) (q.B*gate p k u v i) + f)
      (q.W*(L i (n+1)-L i n)) := by
    unfold L f
    rw [lineNext,← Int.add_assoc]
    exact margin q.load q.strength ok i q.hp (show 0 < (q.T:Int) by have := q.tp; omega)
  have lim := capLine ok q i
  have ⟨dx,du,ds⟩ := x.valid t i
  have ⟨gx,gu,_⟩ := x.valid t (!i)
  have ⟨ha,ac⟩ := x.boost i
  have ⟨hb,be⟩ := x.restore i
  have l := lineBounds q (coord u i) (coord v i) (Nat.le_of_lt hn)
  have l' := lineBounds q (coord u i) (coord v i) hn
  have g := lineBounds q (coord u (!i)) (coord v (!i)) (Nat.le_of_lt hn)
  have gap := x.gap k n hn (!i)
  have me := x.gap k n hn i
  have st := start i
  have sg := start (!i)
  have ode := x.law k n hn i
  change sense p.upper (x.D (t+1) i) (L i (n+1))
  cases h : p.upper <;>
    simp only [sense,own,gate,h,Bool.false_eq_true,↓reduceIte] at sl ac be gap me st sg ode ⊢
  · have z := x.valid (t+1) i
    refine lowerUpdate i ha hb ac be du gx gu ds st (Int.le_trans z.1 z.2.2) lim l.2 l'.2 ?_ q.fineW q.wp sl ode
    by_cases y : min (coord u (!i)) (coord v (!i))-coord (p.forcing k).2 (!i) ≤ 0
    · rw [Int.max_eq_left y,Int.mul_zero]; exact gx
    rw [Int.max_eq_right (by omega),Int.mul_sub]
    unfold t at *
    omega
  · have d : x.d t i ≤ L i n := by rw [← me]; exact st
    have j : x.d t (!i) ≤ q.B*max (coord u (!i)) (coord v (!i)) := by
      rw [← gap]; exact Int.le_trans sg g.2
    rw [me] at ode
    exact upperUpdate i ha hb ac be dx gx gu d (Int.le_trans l.2 lim) l.1 j q.fineW q.wp sl ode

theorem slab (x : Motion q) {k : Nat} {u v : Pair}
    (ok : step p k u v = true) (start : x.bound k u) : x.bound (k+1) v := by
  have track : ∀ n, n ≤ q.T → ∀ i,
      sense p.upper (x.D (k*q.T+n) i) (line q (coord u i) (coord v i) n) := by
    intro n
    induction n with
    | zero => intro _ i; rw [(lineEnds _ _ _).1]; exact start i
    | succ n ih => intro hn; exact substep x ok hn (ih (by omega))
  intro i
  have h := track q.T (Nat.le_refl _) i
  rw [(lineEnds _ _ _).2] at h
  rw [Nat.succ_mul]
  exact h

#print axioms substep
#print axioms slab
end Latch
