import Std
namespace Latch

-- Progress coordinates x and z = 1-y in units of 10^(-11) V.
abbrev Pair := Int × Int
def V : Int := 100000000000
def mv (a : Int) := a * (V / 1000)
def posSq (a : Int) := max 0 a * max 0 a
def channel (a d : Int) := posSq a - posSq (a-d)

structure Setup where
  upper : Bool
  m : Nat
  load : Int := 10
  strength : Int := 10
  -- (left p, right n) and (left n, right p) in voltage units
  boost : Pair := (mv 320, mv 320)
  restore : Pair := (mv 380, mv 380)
  -- rate coefficients and cumulative injection gap on slab k
  forcing : Nat → Pair × Pair

def coord (p : Pair) (i : Bool) := if i then p.2 else p.1
def unit (p : Setup) : Int := 24000*p.load*V*p.m
def dir (p : Setup) : Int := if p.upper then 1 else -1

def rhs (p : Setup) (k : Nat) (u v : Pair) (i : Bool) : Int :=
  let (rate,gap) := p.forcing k
  let d := if p.upper then min (coord u i) (coord v i) else max (coord u i) (coord v i)
  let g := if p.upper then max (coord u (!i)) (coord v (!i)) else
    max 0 (min (coord u (!i)) (coord v (!i)) - coord gap (!i))
  let drive := channel (g - coord p.boost i) (V-d)
  let restore := channel (V-g - coord p.restore i) d
  let drift := if i then 56*drive-42*restore else 42*drive-56*restore
  120*p.strength*drift + coord rate i * V * V

def slack (p : Setup) (k : Nat) (u v : Pair) (i : Bool) : Int :=
  dir p * (unit p * (coord v i - coord u i) - rhs p k u v i)

def legal (p : Setup) (v : Pair) : Bool :=
  let lo := if p.upper then 0 else -V
  lo ≤ v.1 && v.1 ≤ V && lo ≤ v.2 && v.2 ≤ V

def step (p : Setup) (k : Nat) (u v : Pair) : Bool :=
  legal p u && legal p v && slack p k u v false > 0 && slack p k u v true > 0

def join (v : Pair) : Pair := (max 0 v.1, max 0 v.2)

def Band (p : Setup) (d u : Pair) : Prop :=
  if p.upper then d.1 ≤ u.1 ∧ d.2 ≤ u.2 else u.1 ≤ d.1 ∧ u.2 ≤ d.2

-- d is the compared trajectory at knots (ceil for an upper test, floor for
-- a lower test). In the jitter test this is D = d_phys + A_early - A_actual.
-- Missing analytic lemma: an escaping line has a contact on one of the
-- two faces whose slope fails the signed current comparison on the slab.
def ODEstep (p : Setup) (d : Nat → Pair) : Prop :=
  ∀ k u v, Band p (d k) u → legal p u = true → legal p v = true →
    ¬ Band p (d (k+1)) v → ∃ i, slack p k u v i ≤ 0

theorem step_sound {p : Setup} {d : Nat → Pair} (ode : ODEstep p d)
    (nonneg : ∀ k, 0 ≤ (d k).1 ∧ 0 ≤ (d k).2) {k : Nat} {u v : Pair}
    (start : Band p (d k) u) (ok : step p k u v = true) :
    Band p (d (k+1)) (join v) := by
  simp only [step, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hu,hv⟩,h0⟩,h1⟩ := ok
  have h : Band p (d (k+1)) v := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨i, hi⟩ := ode k u v start hu hv fail
    cases i <;> omega
  have hn := nonneg (k+1)
  by_cases hupper : p.upper = true <;> simp [Band, join, hupper] at h ⊢ <;> omega
#print axioms step_sound

-- Endpoint generation is untrusted. Int.tdiv is C++ division toward zero.
def change (p : Setup) (k : Nat) (u v : Pair) (seed i : Bool) : Int :=
  let r := rhs p k u v i
  let old := coord v i - coord u i
  if !seed && dir p * (unit p * old - r) > 0 then coord v i else
    let inc := r.tdiv (unit p) + dir p
    let pad : Int := if seed then 0 else (inc-old).natAbs / 4 + 1
    let next := coord u i + inc + dir p * pad
    if p.upper then next else min next V

def repair (p : Setup) (k : Nat) (u : Pair) : Nat → Pair → Pair
  | 0, v => v
  | n+1, v =>
    let a := change p k u v (n == 11) false
    let b := change p k u (a,v.2) (n == 11) true
    let w := (a,b)
    if w == v && n != 11 then w else repair p k u n w

def replay (p : Setup) : Nat → Nat → Pair → Option Pair
  | 0, _, u => some u
  | n+1, k, u =>
    let v := repair p k u 12 u
    if step p k u v then replay p n (k+1) (join v) else none

theorem replay_sound {p : Setup} {d : Nat → Pair} (ode : ODEstep p d)
    (nonneg : ∀ k, 0 ≤ (d k).1 ∧ 0 ≤ (d k).2)
    {n k : Nat} {u w : Pair} (start : Band p (d k) u)
    (accept : replay p n k u = some w) : Band p (d (k+n)) w := by
  induction n generalizing k u with
  | zero => simp [replay] at accept; subst w; exact start
  | succ n ih =>
    rw [replay] at accept
    split at accept
    · rename_i hs
      rw [show k + (n+1) = k+1+n by omega]
      exact ih (step_sound ode nonneg start hs) accept
    · contradiction
#print axioms replay_sound

def active (k a b : Nat) : Int := if a ≤ k && k < b then 1 else 0

-- Earliest rises 15.975 ps and falls 18.975 ps, three of each, at 320 ticks/ps.
def jitter : Setup where
  upper := false
  m := 320
  boost := (mv 321,mv 321)
  restore := (mv 379,mv 379)
  forcing := fun k =>
    let a := 16*320-8
    let b := 19*320-8
    let gap := fun (t : Int) => (413*V + 40000*t-1)/(40000*t)
    ((3*4130*active k a (a+3840),18*4130*active k b (b+640)),
     (3*gap 12*active k a (a+3856),3*gap 2*active k b (b+656)))

def aligned (m : Nat) (upper : Bool) (link : Int) : Setup where
  upper := upper
  m := m
  forcing := fun k => ((30*link*active k (16*m) (28*m),
                        180*link*active k (19*m) (21*m)),(0,0))

def vertex (mask m : Nat) : Setup where
  upper := true
  m := m
  forcing := fun k =>
    let pulse := fun (j base len : Nat) =>
      let t := (base + if mask.testBit j then 24 else 0)*m
      active k t (t+len*m)
    ((4130*(pulse 0 0 12 + pulse 1 4 12 + pulse 2 8 12),
      24780*(pulse 3 2 2 + pulse 4 6 2 + pulse 5 10 2)),(0,0))

def holds (w : Pair) : Bool := w.1 ≤ V/5 && w.2 ≤ V/5
def flips (w : Pair) : Bool := 4*V/5 ≤ w.1 && 4*V/5 ≤ w.2
def check (p : Setup) (n : Nat) (goal : Pair → Bool) : Bool :=
  match replay p n 0 (0,0) with
  | some w => goal w
  | none => false

theorem check_sound {p : Setup} {d : Nat → Pair} (ode : ODEstep p d)
    (nn : ∀ k, 0 ≤ (d k).1 ∧ 0 ≤ (d k).2) (initial : d 0 = (0,0))
    {n : Nat} {goal : Pair → Bool} (ok : check p n goal = true) :
    ∃ w, Band p (d n) w ∧ goal w = true := by
  have start : Band p (d 0) (0,0) := by rw [initial]; simp [Band]
  unfold check at ok
  split at ok
  · rename_i w hw
    exact ⟨w, by simpa using replay_sound ode nn start hw, ok⟩
  · contradiction
#print axioms check_sound

def lead (w : Pair) : Bool := V - w.1 - w.2 ≥ 3658015900

-- Large finite tables, 64*220 + 27528 + 35840 slab comparisons.
theorem tables :
    ((List.range 64).all fun mask => check (vertex mask 5) 220 holds) = true ∧
    check jitter 27528 flips = true ∧
    check (aligned 1280 true 413) 35840 lead = true := by native_decide
#print axioms tables

theorem corner_hold (mask : Nat) (hm : mask < 64) (d : Nat → Pair)
    (ode : ODEstep (vertex mask 5) d) (nn : ∀ k, 0 ≤ (d k).1 ∧ 0 ≤ (d k).2)
    (start : d 0 = (0,0)) : (d 220).1 ≤ V/5 ∧ (d 220).2 ≤ V/5 := by
  have ok := List.all_eq_true.mp tables.1 mask (List.mem_range.mpr hm)
  obtain ⟨w,hb,hw⟩ := check_sound ode nn start ok
  change (d 220).1 ≤ w.1 ∧ (d 220).2 ≤ w.2 at hb
  simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at hw
  omega
#print axioms corner_hold

theorem jitter_flip (d : Nat → Pair) (ode : ODEstep jitter d)
    (nn : ∀ k, 0 ≤ (d k).1 ∧ 0 ≤ (d k).2) (start : d 0 = (0,0)) :
    4*V/5 ≤ (d 27528).1 ∧ 4*V/5 ≤ (d 27528).2 := by
  obtain ⟨w,hb,hw⟩ := check_sound ode nn start tables.2.1
  change w.1 ≤ (d 27528).1 ∧ w.2 ≤ (d 27528).2 at hb
  simp only [flips, Bool.and_eq_true, decide_eq_true_eq] at hw
  omega
#print axioms jitter_flip

theorem order_at_28 (d : Nat → Pair) (ode : ODEstep (aligned 1280 true 413) d)
    (nn : ∀ k, 0 ≤ (d k).1 ∧ 0 ≤ (d k).2) (start : d 0 = (0,0)) :
    V - (d 35840).1 - (d 35840).2 ≥ 3658015900 := by
  obtain ⟨w,hb,hw⟩ := check_sound ode nn start tables.2.2
  change (d 35840).1 ≤ w.1 ∧ (d 35840).2 ≤ w.2 at hb
  simp only [lead, decide_eq_true_eq] at hw
  omega
#print axioms order_at_28

#eval check (vertex 0 5) 220 holds
#eval decide (lead (51812625968,44523828330) = true)
end Latch
