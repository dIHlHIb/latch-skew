import Std
namespace Draws
-- MT19937. A state consists of a stream delayed by 624 and a stream
-- delayed by 227, terminated at the last available word.
def mask := 4294967295
def seedStep (x i : Nat) := (1812433253 * (x ^^^ (x >>> 30)) + i) &&& mask

def seedWords : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, i, x => x :: seedWords n (i+1) (seedStep x i)

def twist (x y z : Nat) :=
  z ^^^ (((x &&& 2147483648) ||| (y &&& 2147483647)) >>> 1) ^^^
    (if y &&& 1 = 0 then 0 else 2567483615)

def temper (x : Nat) :=
  let a := x ^^^ (x >>> 11)
  let b := a ^^^ ((a <<< 7) &&& 2636928640)
  let c := b ^^^ ((b <<< 15) &&& 4022730752)
  c ^^^ (c >>> 18)

def part : Nat → List Nat → List Nat → List Nat
  | n+1, x::y::xs, z::zs => twist x y z :: part n (y::xs) zs
  | _, _, _ => []

def batch (l : List Nat) :=
  let a := part 227 l (l.drop 397)
  let b := part 227 (l.drop 227) a
  let c := part 170 (l.drop 454 ++ a.take 1) b
  a ++ b ++ c

def initial := seedWords 624 1 8706
def digest (l : List Nat) := l.foldl (fun x y => x + temper y) 0
#print axioms initial
#print axioms temper
end Draws
