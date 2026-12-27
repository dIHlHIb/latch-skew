import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter22712 :
    Part jitter 50 22712 (50467247112, 52667294570) (50568228946, 52771654308) := ⟨by decide +kernel⟩

private theorem segJitter22762 :
    Part jitter 50 22762 (50568228946, 52771654308) (50671504016, 52878436641) := ⟨by decide +kernel⟩

private theorem segJitter22812 :
    Part jitter 50 22812 (50671504016, 52878436641) (50777123048, 52987698920) := ⟨by decide +kernel⟩

private theorem segJitter22862 :
    Part jitter 50 22862 (50777123048, 52987698920) (50885137848, 53099499883) := ⟨by decide +kernel⟩

private theorem segJitter22912 :
    Part jitter 50 22912 (50885137848, 53099499883) (50995601330, 53213899687) := ⟨by decide +kernel⟩

private theorem segJitter22962 :
    Part jitter 50 22962 (50995601330, 53213899687) (51108567536, 53330959918) := ⟨by decide +kernel⟩

private theorem segJitter23012 :
    Part jitter 50 23012 (51108567536, 53330959918) (51224091641, 53450743664) := ⟨by decide +kernel⟩

private theorem segJitter23062 :
    Part jitter 50 23062 (51224091641, 53450743664) (51342229996, 53573315527) := ⟨by decide +kernel⟩

private theorem segJitter23112 :
    Part jitter 50 23112 (51342229996, 53573315527) (51463040150, 53698741666) := ⟨by decide +kernel⟩

private theorem segJitter23162 :
    Part jitter 50 23162 (51463040150, 53698741666) (51586580845, 53827089843) := ⟨by decide +kernel⟩

private theorem segJitter23212 :
    Part jitter 50 23212 (51586580845, 53827089843) (51712912070, 53958429456) := ⟨by decide +kernel⟩

private theorem segJitter23262 :
    Part jitter 50 23262 (51712912070, 53958429456) (51842095055, 54092831586) := ⟨by decide +kernel⟩

private theorem segJitter23312 :
    Part jitter 50 23312 (51842095055, 54092831586) (51974192323, 54230369027) := ⟨by decide +kernel⟩

private theorem segJitter23362 :
    Part jitter 50 23362 (51974192323, 54230369027) (52109267686, 54371116349) := ⟨by decide +kernel⟩

private theorem segJitter23412 :
    Part jitter 50 23412 (52109267686, 54371116349) (52247386276, 54515149935) := ⟨by decide +kernel⟩

private theorem segJitter23462 :
    Part jitter 50 23462 (52247386276, 54515149935) (52388614574, 54662548015) := ⟨by decide +kernel⟩

private theorem segJitter23512 :
    Part jitter 50 23512 (52388614574, 54662548015) (52533020434, 54813390716) := ⟨by decide +kernel⟩

private theorem segJitter23562 :
    Part jitter 50 23562 (52533020434, 54813390716) (52680673096, 54967760137) := ⟨by decide +kernel⟩

private theorem segJitter23612 :
    Part jitter 50 23612 (52680673096, 54967760137) (52831643214, 55125740360) := ⟨by decide +kernel⟩

private theorem segJitter23662 :
    Part jitter 50 23662 (52831643214, 55125740360) (52986002881, 55287417528) := ⟨by decide +kernel⟩

private theorem segJitter23712 :
    Part jitter 50 23712 (52986002881, 55287417528) (53143825652, 55452879878) := ⟨by decide +kernel⟩

private theorem segJitter23762 :
    Part jitter 50 23762 (53143825652, 55452879878) (53305186570, 55622217808) := ⟨by decide +kernel⟩

private theorem segJitter23812 :
    Part jitter 50 23812 (53305186570, 55622217808) (53470162185, 55795523930) := ⟨by decide +kernel⟩

private theorem segJitter23862 :
    Part jitter 50 23862 (53470162185, 55795523930) (53638830569, 55972893120) := ⟨by decide +kernel⟩

private theorem segJitter23912 :
    Part jitter 50 23912 (53638830569, 55972893120) (53811271363, 56154422580) := ⟨by decide +kernel⟩

private theorem segJitter23962 :
    Part jitter 50 23962 (53811271363, 56154422580) (53987565780, 56340211895) := ⟨by decide +kernel⟩

private theorem segJitter24012 :
    Part jitter 50 24012 (53987565780, 56340211895) (54167796630, 56530363095) := ⟨by decide +kernel⟩

private theorem segJitter24062 :
    Part jitter 50 24062 (54167796630, 56530363095) (54352048357, 56724980712) := ⟨by decide +kernel⟩

private theorem segJitter24112 :
    Part jitter 50 24112 (54352048357, 56724980712) (54540407051, 56924171862) := ⟨by decide +kernel⟩

private theorem segJitter24162 :
    Part jitter 50 24162 (54540407051, 56924171862) (54732960469, 57128046283) := ⟨by decide +kernel⟩

private theorem segJitter24212 :
    Part jitter 50 24212 (54732960469, 57128046283) (54929798064, 57336716430) := ⟨by decide +kernel⟩

private theorem segJitter24262 :
    Part jitter 50 24262 (54929798064, 57336716430) (55131010999, 57550297513) := ⟨by decide +kernel⟩

theorem blockJitter22712 :
    Part jitter 1600 22712 (50467247112, 52667294570) (55131010999, 57550297513) :=
  (chain (chain (chain (chain (chain segJitter22712 segJitter22762) (chain segJitter22812 segJitter22862)) (chain (chain segJitter22912 segJitter22962) (chain segJitter23012 segJitter23062))) (chain (chain (chain segJitter23112 segJitter23162) (chain segJitter23212 segJitter23262)) (chain (chain segJitter23312 segJitter23362) (chain segJitter23412 segJitter23462)))) (chain (chain (chain (chain segJitter23512 segJitter23562) (chain segJitter23612 segJitter23662)) (chain (chain segJitter23712 segJitter23762) (chain segJitter23812 segJitter23862))) (chain (chain (chain segJitter23912 segJitter23962) (chain segJitter24012 segJitter24062)) (chain (chain segJitter24112 segJitter24162) (chain segJitter24212 segJitter24262)))))

#print axioms blockJitter22712
end Latch
