import Std
namespace Energy

-- energy.py, at the adverse vertex, with load and strength fixed at 10.
def N : Int := 10000
def H : Int := 1000000000
def slow : Int := 3*4010*N*N
def fast : Int := 6*slow

-- On [l,r], translate x=l+t. A*t² + 2*B*t + C comes from the active hinges.
def piece (i l r : Int) : Int :=
  let terms : List (Int × Int × Int) :=
    [(42,-1,i-3200),(-56,1,i-6200),(56,1,3200),(-42,-1,6200)]
  let (a,b,c) := terms.foldl (fun (a,b,c) (v,s,k) =>
    if s*(l+r-2*k) > 0 then (a+v,b+v*(l-k),c+v*(l-k)*(l-k))
    else (a,b,c)) ((0,0,0) : Int × Int × Int)
  let w := r-l
  let e := max c (c+w*(2*b+w*a))
  if b > 0 && b+w*a < 0 then max e (c+(b*b-a-1)/(-a)) else e

def loss (i : Int) : Int :=
  let cuts := ([0,i,i-3200,i-6200,3200,6200].filter fun x => 0 ≤ x && x ≤ i).mergeSort
  let top := (cuts.zip cuts.tail).foldl (fun best (l,r) =>
    if l < r then max best (piece i l r) else best) (-1000*N*N)
  let z := max 0 (6201-i)
  let worst := top + 98*z*z
  if i ≤ 3200 then max 0 (-worst) else -worst

def slope (d : Int) : Int :=
  let t := 1200*d
  let m := if slow+fast > t then H*(42*slow+100*fast)/(100*(slow+fast-t)) else H*100
  let m := if slow > t then min m (H*42*slow/(100*(slow-t))) else m
  if fast > t then min m (H*fast/(fast-t)) else m

def corner (m d u v : Int) : Bool :=
  100*m*(u+v-1200*d) ≤ H*(42*u+100*v)

structure Sum where
  ok : Bool := true
  area : Int := 0
  fs : Int := 0
  deriving Repr, DecidableEq

def add (s : Sum) (j : Nat) : Sum :=
  let i := (j : Int)+1
  let d := loss i
  let m := slope d
  let ok := s.ok && 0 ≤ d && (i ≤ 2000 || 0 < d) && 0 < m &&
    corner m d 0 0 && corner m d slow 0 && corner m d 0 fast && corner m d slow fast
  let fs := if i > 2000 then (2000000*N + 10*d-1)/(10*d) else 0
  ⟨ok,s.area+m,s.fs+fs⟩

def audit := (List.range 9360).foldl add {}

structure Batch (start count : Nat) (x y : Sum) : Prop where
  ok : (List.range' start count).foldl add x = y

theorem compose {i n m : Nat} {x y z : Sum}
    (s : Batch i n x y) (t : Batch (i+n) m y z) : Batch i (n+m) x z := by
  constructor
  rw [← List.range'_append,Nat.one_mul,List.foldl_append,s.ok,t.ok]

theorem finish {x : Sum} (b : Batch 0 9360 {} x) : audit = x := by
  rw [audit,List.range_eq_range']
  exact b.ok

#print axioms compose
#print axioms finish
end Energy
