import Sampled
namespace Draws

def Words (l : List Nat) := ∀ n ∈ l, n < 2^32

theorem seedValid (n i x : Nat) (h : x < 2^32) : Words (seedWords n i x) := by
  induction n generalizing i x with
  | zero => simp [seedWords,Words]
  | succ n ih =>
    intro a ha
    rw [seedWords] at ha
    rcases List.mem_cons.mp ha with e|e
    · subst a; exact h
    exact ih _ _ (Nat.and_lt_two_pow _ (by decide : mask < 2^32)) a e

theorem twisted (x y z : Nat) (h : z < 2^32) : twist x y z < 2^32 := by
  apply Nat.xor_lt_two_pow
  · apply Nat.xor_lt_two_pow h
    apply Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
    exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (by decide)) (Nat.and_lt_two_pow _ (by decide))
  split <;> decide

theorem tempered (x : Nat) (h : x < 2^32) : temper x < 2^32 := by
  have a := Nat.xor_lt_two_pow h (Nat.lt_of_le_of_lt (Nat.shiftRight_le x 11) h)
  have b := Nat.xor_lt_two_pow a
    (Nat.and_lt_two_pow ((x ^^^ (x >>> 11)) <<< 7) (by decide : 2636928640 < 2^32))
  let t := x ^^^ (x >>> 11)
  let u := t ^^^ ((t <<< 7) &&& 2636928640)
  have c := Nat.xor_lt_two_pow b (Nat.and_lt_two_pow (u <<< 15) (by decide : 4022730752 < 2^32))
  exact Nat.xor_lt_two_pow c (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ 18) c)

theorem wordsPart (n : Nat) (a b : List Nat) (h : Words b) : Words (part n a b) := by
  induction n generalizing a b with
  | zero => simp [part,Words]
  | succ n ih =>
    match a,b with
    | x::y::xs,z::zs =>
      intro t ht
      rw [part] at ht
      rcases List.mem_cons.mp ht with e|e
      · subst t; exact twisted _ _ _ (h _ List.mem_cons_self)
      exact ih (y::xs) zs (fun j e => h j (List.mem_cons_of_mem _ e)) t e
    | [],_ => simp [Words,part]
    | [_],_ => simp [Words,part]
    | _::_::_,[] => simp [Words,part]

theorem Words.drop {l : List Nat} (h : Words l) (n : Nat) : Words (l.drop n) :=
  fun j e => h j (List.mem_of_mem_drop e)

theorem rawValid (n : Nat) : Words (raw (orbit initial n)) := by
  have e : Words (orbit initial n) := by
    induction n with
    | zero => exact seedValid _ _ _ (by decide : 8706 < 2^32)
    | succ n ih =>
      intro j h
      rw [orbit,advance] at h
      rcases List.mem_append.mp h with a|a
      · exact ih.drop _ j a
      exact wordsPart _ _ _ (ih.drop _) j a
  exact wordsPart _ _ _ (e.drop _)

def Bounded (s : Starts) := s.a < 4294967296 ∧ s.b < 4294967296 ∧
  s.c < 4294967296 ∧ s.d < 4294967296 ∧ s.e < 4294967296 ∧ s.f < 4294967296

theorem lengthPart (n : Nat) (x y : List Nat) (a : n+1 ≤ x.length) (b : n ≤ y.length) :
    (part n x y).length = n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    match x,y with
    | u::v::z,w::t =>
      rw [part,List.length_cons,ih] <;> simp at a b ⊢ <;> omega
    | [],_ => simp at a
    | [_],_ => simp at a
    | _::_::_,[] => simp at b

theorem rawLength (n : Nat) : (raw (orbit initial n)).length = 200 := by
  have h (l : List Nat) (e : l.length = 624) : (raw l).length = 200 :=
    lengthPart _ _ _ (by omega) (by rw [List.length_drop,e]; decide)
  apply h
  induction n with
  | zero => change initial.length = 624; decide +kernel
  | succ n ih => rw [orbit,advance,List.length_append,List.length_drop,h _ ih,ih]

theorem bounds (n i : Nat) (hi : i < 20) : Bounded (draw (orbit initial n) i) := by
  let l := (raw (orbit initial n)).drop (10*i+4)
  have b : 6 ≤ l.length := by unfold l; rw [List.length_drop,rawLength]; omega
  have e (j : Nat) (hj : j < 6) : temper l[j]! < 4294967296 := by
    apply tempered
    rw [getElem!_pos l j (by omega)]
    exact (rawValid n).drop _ _ (List.getElem_mem _)
  exact ⟨e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),
    e 4 (by decide),e 5 (by decide)⟩

#print axioms bounds
end Draws
