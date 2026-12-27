import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segOrder34880 :
    Part (aligned 1280 true 413) 50 34880 (48364951615, 44059927695) (48543384456, 44074498410) := ⟨by decide +kernel⟩

private theorem segOrder34930 :
    Part (aligned 1280 true 413) 50 34930 (48543384456, 44074498410) (48721906462, 44090109058) := ⟨by decide +kernel⟩

private theorem segOrder34980 :
    Part (aligned 1280 true 413) 50 34980 (48721906462, 44090109058) (48900523756, 44106761925) := ⟨by decide +kernel⟩

private theorem segOrder35030 :
    Part (aligned 1280 true 413) 50 35030 (48900523756, 44106761925) (49079242478, 44124459328) := ⟨by decide +kernel⟩

private theorem segOrder35080 :
    Part (aligned 1280 true 413) 50 35080 (49079242478, 44124459328) (49258068791, 44143203621) := ⟨by decide +kernel⟩

private theorem segOrder35130 :
    Part (aligned 1280 true 413) 50 35130 (49258068791, 44143203621) (49437008838, 44162997213) := ⟨by decide +kernel⟩

private theorem segOrder35180 :
    Part (aligned 1280 true 413) 50 35180 (49437008838, 44162997213) (49616068820, 44183842531) := ⟨by decide +kernel⟩

private theorem segOrder35230 :
    Part (aligned 1280 true 413) 50 35230 (49616068820, 44183842531) (49795254905, 44205742058) := ⟨by decide +kernel⟩

private theorem segOrder35280 :
    Part (aligned 1280 true 413) 50 35280 (49795254905, 44205742058) (49974573287, 44228698304) := ⟨by decide +kernel⟩

private theorem segOrder35330 :
    Part (aligned 1280 true 413) 50 35330 (49974573287, 44228698304) (50154030192, 44252713831) := ⟨by decide +kernel⟩

private theorem segOrder35380 :
    Part (aligned 1280 true 413) 50 35380 (50154030192, 44252713831) (50333631817, 44277791244) := ⟨by decide +kernel⟩

private theorem segOrder35430 :
    Part (aligned 1280 true 413) 50 35430 (50333631817, 44277791244) (50513384402, 44303933177) := ⟨by decide +kernel⟩

private theorem segOrder35480 :
    Part (aligned 1280 true 413) 50 35480 (50513384402, 44303933177) (50693294198, 44331142312) := ⟨by decide +kernel⟩

private theorem segOrder35530 :
    Part (aligned 1280 true 413) 50 35530 (50693294198, 44331142312) (50873367439, 44359421370) := ⟨by decide +kernel⟩

private theorem segOrder35580 :
    Part (aligned 1280 true 413) 50 35580 (50873367439, 44359421370) (51053610404, 44388773116) := ⟨by decide +kernel⟩

private theorem segOrder35630 :
    Part (aligned 1280 true 413) 50 35630 (51053610404, 44388773116) (51234029357, 44419200360) := ⟨by decide +kernel⟩

private theorem segOrder35680 :
    Part (aligned 1280 true 413) 50 35680 (51234029357, 44419200360) (51414630578, 44450705942) := ⟨by decide +kernel⟩

private theorem segOrder35730 :
    Part (aligned 1280 true 413) 50 35730 (51414630578, 44450705942) (51595420397, 44483292767) := ⟨by decide +kernel⟩

private theorem segOrder35780 :
    Part (aligned 1280 true 413) 50 35780 (51595420397, 44483292767) (51776405086, 44516963765) := ⟨by decide +kernel⟩

private theorem segOrder35830 :
    Part (aligned 1280 true 413) 10 35830 (51776405086, 44516963765) (51812625968, 44523828330) := ⟨by decide +kernel⟩

theorem blockOrder34880 :
    Part (aligned 1280 true 413) 960 34880 (48364951615, 44059927695) (51812625968, 44523828330) :=
  (chain (chain (chain (chain segOrder34880 segOrder34930) (chain segOrder34980 (chain segOrder35030 segOrder35080))) (chain (chain segOrder35130 segOrder35180) (chain segOrder35230 (chain segOrder35280 segOrder35330)))) (chain (chain (chain segOrder35380 segOrder35430) (chain segOrder35480 (chain segOrder35530 segOrder35580))) (chain (chain segOrder35630 segOrder35680) (chain segOrder35730 (chain segOrder35780 segOrder35830)))))

#print axioms blockOrder34880
end Latch
