import FastStrip
import Rates
namespace Energy
-- A compact minorant for the strip loss. Its four quadratic pieces,
-- and the location of its maximum, are checked against the full audit.
def minor (j : Nat) : Nat :=
  let i := j+1
  (if i ≤ 1550 then 1041992*i - (84*i*i+2430596)
   else if i ≤ 5400 then 1240392*i - (148*i*i+156190596)
   else if i ≤ 6200 then 1531992*i - (175*i*i+943510597)
   else 21*i*i+6593159999-898800*i) / 2

def test (j : Nat) :=
  decide ((minor j:Int) ≤ quickLoss ((j:Int)+1)) &&
    (if j < 4190 then decide (minor j ≤ minor (j+1)) else decide (minor (j+1) ≤ minor j))

def Checked (a n : Nat) : Prop := ∀ j, a ≤ j → j < a+n → test j = true

theorem allOk {a n : Nat} (e : (List.range' a n).all test = true) : Checked a n := by
  intro j h l
  exact List.all_eq_true.mp e j (by simp; omega)

theorem cat {a n m : Nat} (h : Checked a n) (g : Checked (a+n) m) : Checked a (n+m) := by
  intro j hj he
  by_cases l : j < a+n
  · exact h j hj l
  exact g j (by omega) (by omega)

theorem splitTest {j : Nat} (h : test j = true) :
    decide ((minor j:Int) ≤ quickLoss ((j:Int)+1)) = true ∧
    (if j < 4190 then decide (minor j ≤ minor (j+1)) else decide (minor (j+1) ≤ minor j)) = true := by
  simpa only [test,Bool.and_eq_true] using h

theorem lower (ok : Checked 0 9360) (j : Nat) (hj : j < 9360) : (minor j:Int) ≤ D j := by
  have h := (splitTest (ok j (by omega) hj)).1
  rw [decide_eq_true_eq] at h
  simpa only [quickLoss,orderEq,D,loss] using h

theorem trough (ok : Checked 0 9360) (a b j : Nat) (l : a ≤ j) (h : j ≤ b)
    (u : b < 9360) : min (minor a) (minor b) ≤ minor j := by
  by_cases e : j ≤ 4190
  · suffices minor a ≤ minor j by omega
    clear h u
    induction j with
    | zero => have : a = 0 := by omega
              subst a; exact Nat.le_refl _
    | succ j ih =>
      by_cases t : a = j+1
      · rw [t]; exact Nat.le_refl _
      have z := (splitTest (ok j (by omega) (by omega))).2
      rw [if_pos (by omega),decide_eq_true_eq] at z
      exact Nat.le_trans (ih (by omega) (by omega)) z
  suffices minor b ≤ minor j by omega
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases t : j = b+1
    · rw [t]; exact Nat.le_refl _
    have z := (splitTest (ok b (by omega) (by omega))).2
    rw [if_neg (by omega),decide_eq_true_eq] at z
    exact Nat.le_trans z (ih (by omega) (by omega))

#print axioms lower
#print axioms trough
end Energy
