import Scalar
import Generator
namespace Draws
open Energy

-- Consecutive groups of twenty 10-word draws. The next 200 raw words
-- only depend on the preceding 624 since 200 ≤ 227.
def raw (l : List Nat) := part 200 l (l.drop 397)
def advance (l : List Nat) := l.drop 200 ++ raw l

structure Starts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def draw (l : List Nat) (i : Nat) : Starts :=
  let w := (raw l).drop (10*i+4)
  ⟨temper w[0]!, temper w[1]!, temper w[2]!, temper w[3]!, temper w[4]!, temper w[5]!⟩

def on (word base : Nat) := base + 24000*word/4294967296

-- A ramp intersecting this slab is charged for its entire duration.
def covers (t u a len : Nat) : Nat := if t < a+len+1 && a < u then 1 else 0

def count (s : Starts) (t u : Nat) :=
  covers t u (on s.a 0) 12000 + covers t u (on s.b 4000) 12000 +
  covers t u (on s.c 8000) 12000 + 6*(covers t u (on s.d 2000) 2000 +
  covers t u (on s.e 6000) 2000 + covers t u (on s.f 10000) 2000)

def minD (x y : Nat) := min (minor (min x y/100-1)) (minor (max x y/100))

def line (r t u x y : Nat) : Bool :=
  t < u && y < 936000 &&
    x*240000000 + r*4130000000*(u-t) ≤ y*240000000 + 12*minD x y*(u-t)

-- Pack each knot as 10^6 times the time in fs plus the progress in µV.
def follow (s : Starts) : List Nat → Nat → Nat → Bool
  | [], t, _ => t == 44000
  | w::ws, t, x =>
    let u := w/1000000
    let y := w%1000000
    line (count s t u) t u x y && follow s ws u y

def verify (l : List Nat) (p : List (List Nat)) :=
  (List.range 20).all (fun i => follow (draw l i) p[i]! 0 0)

def Safe (s : Starts) := ∃ ws, follow s ws 0 0 = true

def orbit (l : List Nat) : Nat → List Nat
  | 0 => l
  | n+1 => advance (orbit l n)

structure Series (n : Nat) (l r : List Nat) : Prop where
  endpoint : orbit l n = r
  holds : ∀ j, j < n → ∀ i, i < 20 → Safe (draw (orbit l j) i)

theorem single (l r : List Nat) (p : List (List Nat))
    (a : advance l = r) (e : verify l p = true) : Series 1 l r := by
  refine ⟨a,?_⟩
  intro j h i hi
  have : j = 0 := by omega
  subst j
  exact ⟨p[i]!,List.all_eq_true.mp e i (List.mem_range.mpr hi)⟩

theorem plus {n m : Nat} {l c r : List Nat} (x : Series n l c) (y : Series m c r) :
    Series (n+m) l r := by
  have e (k : Nat) : orbit l (n+k) = orbit c k := by
    induction k with
    | zero => exact x.endpoint
    | succ k ih => rw [← Nat.add_assoc,orbit,ih,orbit]
  refine ⟨(e m).trans y.endpoint,?_⟩
  intro j h
  by_cases lt : j < n
  · exact x.holds j lt
  rw [show j=n+(j-n) by omega,e]
  exact y.holds _ (by omega)

#print axioms single
#print axioms plus
end Draws
