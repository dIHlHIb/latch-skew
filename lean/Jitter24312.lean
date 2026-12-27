import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter24312 :
    Part jitter 50 24312 (55131010999, 57550297513) (55336692182, 57768907595) := ⟨by decide +kernel⟩

private theorem segJitter24362 :
    Part jitter 50 24362 (55336692182, 57768907595) (55546936274, 57992667648) := ⟨by decide +kernel⟩

private theorem segJitter24412 :
    Part jitter 50 24412 (55546936274, 57992667648) (55761839719, 58221701645) := ⟨by decide +kernel⟩

private theorem segJitter24462 :
    Part jitter 50 24462 (55761839719, 58221701645) (55981500753, 58456136607) := ⟨by decide +kernel⟩

private theorem segJitter24512 :
    Part jitter 50 24512 (55981500753, 58456136607) (56206019436, 58696102707) := ⟨by decide +kernel⟩

private theorem segJitter24562 :
    Part jitter 50 24562 (56206019436, 58696102707) (56435497669, 58941733341) := ⟨by decide +kernel⟩

private theorem segJitter24612 :
    Part jitter 50 24612 (56435497669, 58941733341) (56670039205, 59193165215) := ⟨by decide +kernel⟩

private theorem segJitter24662 :
    Part jitter 50 24662 (56670039205, 59193165215) (56909749669, 59450538409) := ⟨by decide +kernel⟩

private theorem segJitter24712 :
    Part jitter 50 24712 (56909749669, 59450538409) (57154736571, 59713996492) := ⟨by decide +kernel⟩

private theorem segJitter24762 :
    Part jitter 50 24762 (57154736571, 59713996492) (57405109346, 59983686588) := ⟨by decide +kernel⟩

private theorem segJitter24812 :
    Part jitter 50 24812 (57405109346, 59983686588) (57660979329, 60259759475) := ⟨by decide +kernel⟩

private theorem segJitter24862 :
    Part jitter 50 24862 (57660979329, 60259759475) (57922459794, 60542369683) := ⟨by decide +kernel⟩

private theorem segJitter24912 :
    Part jitter 50 24912 (57922459794, 60542369683) (58189665955, 60831675568) := ⟨by decide +kernel⟩

private theorem segJitter24962 :
    Part jitter 50 24962 (58189665955, 60831675568) (58462714989, 61127839434) := ⟨by decide +kernel⟩

private theorem segJitter25012 :
    Part jitter 50 25012 (58462714989, 61127839434) (58741726028, 61431027610) := ⟨by decide +kernel⟩

private theorem segJitter25062 :
    Part jitter 50 25062 (58741726028, 61431027610) (59026820176, 61741410573) := ⟨by decide +kernel⟩

private theorem segJitter25112 :
    Part jitter 50 25112 (59026820176, 61741410573) (59318120510, 62059163037) := ⟨by decide +kernel⟩

private theorem segJitter25162 :
    Part jitter 50 25162 (59318120510, 62059163037) (59615761984, 62384464109) := ⟨by decide +kernel⟩

private theorem segJitter25212 :
    Part jitter 50 25212 (59615761984, 62384464109) (59919943289, 62717498331) := ⟨by decide +kernel⟩

private theorem segJitter25262 :
    Part jitter 50 25262 (59919943289, 62717498331) (60230893553, 63058457138) := ⟨by decide +kernel⟩

private theorem segJitter25312 :
    Part jitter 50 25312 (60230893553, 63058457138) (60548851107, 63407539366) := ⟨by decide +kernel⟩

private theorem segJitter25362 :
    Part jitter 50 25362 (60548851107, 63407539366) (60874063920, 63764951558) := ⟨by decide +kernel⟩

private theorem segJitter25412 :
    Part jitter 50 25412 (60874063920, 63764951558) (61206790074, 64130908358) := ⟨by decide +kernel⟩

private theorem segJitter25462 :
    Part jitter 50 25462 (61206790074, 64130908358) (61547298282, 64505632860) := ⟨by decide +kernel⟩

private theorem segJitter25512 :
    Part jitter 50 25512 (61547298282, 64505632860) (61895868438, 64889357023) := ⟨by decide +kernel⟩

private theorem segJitter25562 :
    Part jitter 50 25562 (61895868438, 64889357023) (62252792166, 65282323099) := ⟨by decide +kernel⟩

private theorem segJitter25612 :
    Part jitter 50 25612 (62252792166, 65282323099) (62618373767, 65684819692) := ⟨by decide +kernel⟩

private theorem segJitter25662 :
    Part jitter 50 25662 (62618373767, 65684819692) (62992932000, 66097194884) := ⟨by decide +kernel⟩

private theorem segJitter25712 :
    Part jitter 50 25712 (62992932000, 66097194884) (63376801474, 66519816947) := ⟨by decide +kernel⟩

private theorem segJitter25762 :
    Part jitter 50 25762 (63376801474, 66519816947) (63770333631, 66953072701) := ⟨by decide +kernel⟩

private theorem segJitter25812 :
    Part jitter 50 25812 (63770333631, 66953072701) (64173897823, 67397368668) := ⟨by decide +kernel⟩

private theorem segJitter25862 :
    Part jitter 50 25862 (64173897823, 67397368668) (64587877447, 67853125609) := ⟨by decide +kernel⟩

theorem blockJitter24312 :
    Part jitter 1600 24312 (55131010999, 57550297513) (64587877447, 67853125609) :=
  (chain (chain (chain (chain (chain segJitter24312 segJitter24362) (chain segJitter24412 segJitter24462)) (chain (chain segJitter24512 segJitter24562) (chain segJitter24612 segJitter24662))) (chain (chain (chain segJitter24712 segJitter24762) (chain segJitter24812 segJitter24862)) (chain (chain segJitter24912 segJitter24962) (chain segJitter25012 segJitter25062)))) (chain (chain (chain (chain segJitter25112 segJitter25162) (chain segJitter25212 segJitter25262)) (chain (chain segJitter25312 segJitter25362) (chain segJitter25412 segJitter25462))) (chain (chain (chain segJitter25512 segJitter25562) (chain segJitter25612 segJitter25662)) (chain (chain segJitter25712 segJitter25762) (chain segJitter25812 segJitter25862)))))

#print axioms blockJitter24312
end Latch
