import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segOrder20480 :
    Part (aligned 1280 true 413) 50 20480 (3687, 4916) (200330877, 4932) := ⟨by decide +kernel⟩

private theorem segOrder20530 :
    Part (aligned 1280 true 413) 50 20530 (200330877, 4932) (397967667, 4948) := ⟨by decide +kernel⟩

private theorem segOrder20580 :
    Part (aligned 1280 true 413) 50 20580 (397967667, 4948) (592958618, 4963) := ⟨by decide +kernel⟩

private theorem segOrder20630 :
    Part (aligned 1280 true 413) 50 20630 (592958618, 4963) (785347363, 4979) := ⟨by decide +kernel⟩

private theorem segOrder20680 :
    Part (aligned 1280 true 413) 50 20680 (785347363, 4979) (975176626, 4995) := ⟨by decide +kernel⟩

private theorem segOrder20730 :
    Part (aligned 1280 true 413) 50 20730 (975176626, 4995) (1162488232, 5010) := ⟨by decide +kernel⟩

private theorem segOrder20780 :
    Part (aligned 1280 true 413) 50 20780 (1162488232, 5010) (1347323154, 5025) := ⟨by decide +kernel⟩

private theorem segOrder20830 :
    Part (aligned 1280 true 413) 50 20830 (1347323154, 5025) (1529721513, 5040) := ⟨by decide +kernel⟩

private theorem segOrder20880 :
    Part (aligned 1280 true 413) 50 20880 (1529721513, 5040) (1709722616, 5055) := ⟨by decide +kernel⟩

private theorem segOrder20930 :
    Part (aligned 1280 true 413) 50 20930 (1709722616, 5055) (1887364966, 5070) := ⟨by decide +kernel⟩

private theorem segOrder20980 :
    Part (aligned 1280 true 413) 50 20980 (1887364966, 5070) (2062686289, 5085) := ⟨by decide +kernel⟩

private theorem segOrder21030 :
    Part (aligned 1280 true 413) 50 21030 (2062686289, 5085) (2235723554, 5100) := ⟨by decide +kernel⟩

private theorem segOrder21080 :
    Part (aligned 1280 true 413) 50 21080 (2235723554, 5100) (2406512976, 5115) := ⟨by decide +kernel⟩

private theorem segOrder21130 :
    Part (aligned 1280 true 413) 50 21130 (2406512976, 5115) (2575090060, 5129) := ⟨by decide +kernel⟩

private theorem segOrder21180 :
    Part (aligned 1280 true 413) 50 21180 (2575090060, 5129) (2741489604, 5143) := ⟨by decide +kernel⟩

private theorem segOrder21230 :
    Part (aligned 1280 true 413) 50 21230 (2741489604, 5143) (2905745715, 5158) := ⟨by decide +kernel⟩

private theorem segOrder21280 :
    Part (aligned 1280 true 413) 50 21280 (2905745715, 5158) (3067891835, 5172) := ⟨by decide +kernel⟩

private theorem segOrder21330 :
    Part (aligned 1280 true 413) 50 21330 (3067891835, 5172) (3227960745, 5186) := ⟨by decide +kernel⟩

private theorem segOrder21380 :
    Part (aligned 1280 true 413) 50 21380 (3227960745, 5186) (3385984591, 5200) := ⟨by decide +kernel⟩

private theorem segOrder21430 :
    Part (aligned 1280 true 413) 50 21430 (3385984591, 5200) (3541994898, 5214) := ⟨by decide +kernel⟩

private theorem segOrder21480 :
    Part (aligned 1280 true 413) 50 21480 (3541994898, 5214) (3696022580, 5228) := ⟨by decide +kernel⟩

private theorem segOrder21530 :
    Part (aligned 1280 true 413) 50 21530 (3696022580, 5228) (3848097960, 5241) := ⟨by decide +kernel⟩

private theorem segOrder21580 :
    Part (aligned 1280 true 413) 50 21580 (3848097960, 5241) (3998250782, 5255) := ⟨by decide +kernel⟩

private theorem segOrder21630 :
    Part (aligned 1280 true 413) 50 21630 (3998250782, 5255) (4146510219, 5268) := ⟨by decide +kernel⟩

private theorem segOrder21680 :
    Part (aligned 1280 true 413) 50 21680 (4146510219, 5268) (4292904893, 5282) := ⟨by decide +kernel⟩

private theorem segOrder21730 :
    Part (aligned 1280 true 413) 50 21730 (4292904893, 5282) (4437462898, 5295) := ⟨by decide +kernel⟩

private theorem segOrder21780 :
    Part (aligned 1280 true 413) 50 21780 (4437462898, 5295) (4580211786, 5308) := ⟨by decide +kernel⟩

private theorem segOrder21830 :
    Part (aligned 1280 true 413) 50 21830 (4580211786, 5308) (4721178605, 5321) := ⟨by decide +kernel⟩

private theorem segOrder21880 :
    Part (aligned 1280 true 413) 50 21880 (4721178605, 5321) (4860389896, 5334) := ⟨by decide +kernel⟩

private theorem segOrder21930 :
    Part (aligned 1280 true 413) 50 21930 (4860389896, 5334) (4997871706, 5347) := ⟨by decide +kernel⟩

private theorem segOrder21980 :
    Part (aligned 1280 true 413) 50 21980 (4997871706, 5347) (5133649614, 5360) := ⟨by decide +kernel⟩

private theorem segOrder22030 :
    Part (aligned 1280 true 413) 50 22030 (5133649614, 5360) (5267748717, 5372) := ⟨by decide +kernel⟩

theorem blockOrder20480 :
    Part (aligned 1280 true 413) 1600 20480 (3687, 4916) (5267748717, 5372) :=
  (chain (chain (chain (chain (chain segOrder20480 segOrder20530) (chain segOrder20580 segOrder20630)) (chain (chain segOrder20680 segOrder20730) (chain segOrder20780 segOrder20830))) (chain (chain (chain segOrder20880 segOrder20930) (chain segOrder20980 segOrder21030)) (chain (chain segOrder21080 segOrder21130) (chain segOrder21180 segOrder21230)))) (chain (chain (chain (chain segOrder21280 segOrder21330) (chain segOrder21380 segOrder21430)) (chain (chain segOrder21480 segOrder21530) (chain segOrder21580 segOrder21630))) (chain (chain (chain segOrder21680 segOrder21730) (chain segOrder21780 segOrder21830)) (chain (chain segOrder21880 segOrder21930) (chain segOrder21980 segOrder22030)))))

#print axioms blockOrder20480
end Latch
