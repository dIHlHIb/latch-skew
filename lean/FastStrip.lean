import StripSort
namespace Energy

def quickLoss (i : Int) : Int :=
  let cuts := order ([0,i,i-3200,i-6200,3200,6200].filter fun x => 0 ≤ x && x ≤ i)
  let top := (cuts.zip cuts.tail).foldl (fun best (l,r) =>
    if l < r then max best (piece i l r) else best) (-1000*N*N)
  let z := max 0 (6201-i)
  let worst := top + 98*z*z
  if i ≤ 3200 then max 0 (-worst) else -worst

def quickAdd (s : Sum) (j : Nat) : Sum :=
  let i := (j : Int)+1
  let d := quickLoss i
  let m := slope d
  let ok := s.ok && 0 ≤ d && (i ≤ 2000 || 0 < d) && 0 < m &&
    corner m d 0 0 && corner m d slow 0 && corner m d 0 fast && corner m d slow fast
  let fs := if i > 2000 then (2000000*N + 10*d-1)/(10*d) else 0
  ⟨ok,s.area+m,s.fs+fs⟩

theorem agrees : quickAdd = add := by
  funext s j
  simp only [quickAdd,add,quickLoss,loss,orderEq]

theorem batchOf {i n : Nat} {x y : Sum}
    (e : (List.range' i n).foldl quickAdd x = y) : Batch i n x y := by
  rw [agrees] at e
  exact ⟨e⟩

#print axioms agrees
#print axioms batchOf
end Energy
