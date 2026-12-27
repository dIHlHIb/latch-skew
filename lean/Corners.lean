import Corners0
import Corners1
import Corners2
import Corners3
import Corners4
import Corners5
import Corners6
import Corners7

namespace Latch

theorem allMasks (i : Nat) (hi : i < 64) : check (vertex i 5) 220 holds = true := by
  by_cases h : i=0
  · subst i; exact mask0
  by_cases h : i=1
  · subst i; exact mask1
  by_cases h : i=2
  · subst i; exact mask2
  by_cases h : i=3
  · subst i; exact mask3
  by_cases h : i=4
  · subst i; exact mask4
  by_cases h : i=5
  · subst i; exact mask5
  by_cases h : i=6
  · subst i; exact mask6
  by_cases h : i=7
  · subst i; exact mask7
  by_cases h : i=8
  · subst i; exact mask8
  by_cases h : i=9
  · subst i; exact mask9
  by_cases h : i=10
  · subst i; exact mask10
  by_cases h : i=11
  · subst i; exact mask11
  by_cases h : i=12
  · subst i; exact mask12
  by_cases h : i=13
  · subst i; exact mask13
  by_cases h : i=14
  · subst i; exact mask14
  by_cases h : i=15
  · subst i; exact mask15
  by_cases h : i=16
  · subst i; exact mask16
  by_cases h : i=17
  · subst i; exact mask17
  by_cases h : i=18
  · subst i; exact mask18
  by_cases h : i=19
  · subst i; exact mask19
  by_cases h : i=20
  · subst i; exact mask20
  by_cases h : i=21
  · subst i; exact mask21
  by_cases h : i=22
  · subst i; exact mask22
  by_cases h : i=23
  · subst i; exact mask23
  by_cases h : i=24
  · subst i; exact mask24
  by_cases h : i=25
  · subst i; exact mask25
  by_cases h : i=26
  · subst i; exact mask26
  by_cases h : i=27
  · subst i; exact mask27
  by_cases h : i=28
  · subst i; exact mask28
  by_cases h : i=29
  · subst i; exact mask29
  by_cases h : i=30
  · subst i; exact mask30
  by_cases h : i=31
  · subst i; exact mask31
  by_cases h : i=32
  · subst i; exact mask32
  by_cases h : i=33
  · subst i; exact mask33
  by_cases h : i=34
  · subst i; exact mask34
  by_cases h : i=35
  · subst i; exact mask35
  by_cases h : i=36
  · subst i; exact mask36
  by_cases h : i=37
  · subst i; exact mask37
  by_cases h : i=38
  · subst i; exact mask38
  by_cases h : i=39
  · subst i; exact mask39
  by_cases h : i=40
  · subst i; exact mask40
  by_cases h : i=41
  · subst i; exact mask41
  by_cases h : i=42
  · subst i; exact mask42
  by_cases h : i=43
  · subst i; exact mask43
  by_cases h : i=44
  · subst i; exact mask44
  by_cases h : i=45
  · subst i; exact mask45
  by_cases h : i=46
  · subst i; exact mask46
  by_cases h : i=47
  · subst i; exact mask47
  by_cases h : i=48
  · subst i; exact mask48
  by_cases h : i=49
  · subst i; exact mask49
  by_cases h : i=50
  · subst i; exact mask50
  by_cases h : i=51
  · subst i; exact mask51
  by_cases h : i=52
  · subst i; exact mask52
  by_cases h : i=53
  · subst i; exact mask53
  by_cases h : i=54
  · subst i; exact mask54
  by_cases h : i=55
  · subst i; exact mask55
  by_cases h : i=56
  · subst i; exact mask56
  by_cases h : i=57
  · subst i; exact mask57
  by_cases h : i=58
  · subst i; exact mask58
  by_cases h : i=59
  · subst i; exact mask59
  by_cases h : i=60
  · subst i; exact mask60
  by_cases h : i=61
  · subst i; exact mask61
  by_cases h : i=62
  · subst i; exact mask62
  by_cases h : i=63
  · subst i; exact mask63
  omega

#print axioms allMasks
end Latch
