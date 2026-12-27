import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segOrder1600 :
    Part (aligned 1280 true 413) 50 1600 (1600, 1600) (1650, 1650) := ⟨by decide +kernel⟩

private theorem segOrder1650 :
    Part (aligned 1280 true 413) 50 1650 (1650, 1650) (1700, 1700) := ⟨by decide +kernel⟩

private theorem segOrder1700 :
    Part (aligned 1280 true 413) 50 1700 (1700, 1700) (1750, 1750) := ⟨by decide +kernel⟩

private theorem segOrder1750 :
    Part (aligned 1280 true 413) 50 1750 (1750, 1750) (1800, 1800) := ⟨by decide +kernel⟩

private theorem segOrder1800 :
    Part (aligned 1280 true 413) 50 1800 (1800, 1800) (1850, 1850) := ⟨by decide +kernel⟩

private theorem segOrder1850 :
    Part (aligned 1280 true 413) 50 1850 (1850, 1850) (1900, 1900) := ⟨by decide +kernel⟩

private theorem segOrder1900 :
    Part (aligned 1280 true 413) 50 1900 (1900, 1900) (1950, 1950) := ⟨by decide +kernel⟩

private theorem segOrder1950 :
    Part (aligned 1280 true 413) 50 1950 (1950, 1950) (2000, 2000) := ⟨by decide +kernel⟩

private theorem segOrder2000 :
    Part (aligned 1280 true 413) 50 2000 (2000, 2000) (2050, 2050) := ⟨by decide +kernel⟩

private theorem segOrder2050 :
    Part (aligned 1280 true 413) 50 2050 (2050, 2050) (2100, 2100) := ⟨by decide +kernel⟩

private theorem segOrder2100 :
    Part (aligned 1280 true 413) 50 2100 (2100, 2100) (2150, 2150) := ⟨by decide +kernel⟩

private theorem segOrder2150 :
    Part (aligned 1280 true 413) 50 2150 (2150, 2150) (2200, 2200) := ⟨by decide +kernel⟩

private theorem segOrder2200 :
    Part (aligned 1280 true 413) 50 2200 (2200, 2200) (2250, 2250) := ⟨by decide +kernel⟩

private theorem segOrder2250 :
    Part (aligned 1280 true 413) 50 2250 (2250, 2250) (2300, 2300) := ⟨by decide +kernel⟩

private theorem segOrder2300 :
    Part (aligned 1280 true 413) 50 2300 (2300, 2300) (2350, 2350) := ⟨by decide +kernel⟩

private theorem segOrder2350 :
    Part (aligned 1280 true 413) 50 2350 (2350, 2350) (2400, 2400) := ⟨by decide +kernel⟩

private theorem segOrder2400 :
    Part (aligned 1280 true 413) 50 2400 (2400, 2400) (2450, 2450) := ⟨by decide +kernel⟩

private theorem segOrder2450 :
    Part (aligned 1280 true 413) 50 2450 (2450, 2450) (2500, 2500) := ⟨by decide +kernel⟩

private theorem segOrder2500 :
    Part (aligned 1280 true 413) 50 2500 (2500, 2500) (2550, 2550) := ⟨by decide +kernel⟩

private theorem segOrder2550 :
    Part (aligned 1280 true 413) 50 2550 (2550, 2550) (2600, 2600) := ⟨by decide +kernel⟩

private theorem segOrder2600 :
    Part (aligned 1280 true 413) 50 2600 (2600, 2600) (2650, 2650) := ⟨by decide +kernel⟩

private theorem segOrder2650 :
    Part (aligned 1280 true 413) 50 2650 (2650, 2650) (2700, 2700) := ⟨by decide +kernel⟩

private theorem segOrder2700 :
    Part (aligned 1280 true 413) 50 2700 (2700, 2700) (2750, 2750) := ⟨by decide +kernel⟩

private theorem segOrder2750 :
    Part (aligned 1280 true 413) 50 2750 (2750, 2750) (2800, 2800) := ⟨by decide +kernel⟩

private theorem segOrder2800 :
    Part (aligned 1280 true 413) 50 2800 (2800, 2800) (2850, 2850) := ⟨by decide +kernel⟩

private theorem segOrder2850 :
    Part (aligned 1280 true 413) 50 2850 (2850, 2850) (2900, 2900) := ⟨by decide +kernel⟩

private theorem segOrder2900 :
    Part (aligned 1280 true 413) 50 2900 (2900, 2900) (2950, 2950) := ⟨by decide +kernel⟩

private theorem segOrder2950 :
    Part (aligned 1280 true 413) 50 2950 (2950, 2950) (3000, 3000) := ⟨by decide +kernel⟩

private theorem segOrder3000 :
    Part (aligned 1280 true 413) 50 3000 (3000, 3000) (3050, 3050) := ⟨by decide +kernel⟩

private theorem segOrder3050 :
    Part (aligned 1280 true 413) 50 3050 (3050, 3050) (3100, 3100) := ⟨by decide +kernel⟩

private theorem segOrder3100 :
    Part (aligned 1280 true 413) 50 3100 (3100, 3100) (3150, 3150) := ⟨by decide +kernel⟩

private theorem segOrder3150 :
    Part (aligned 1280 true 413) 50 3150 (3150, 3150) (3200, 3200) := ⟨by decide +kernel⟩

theorem blockOrder1600 :
    Part (aligned 1280 true 413) 1600 1600 (1600, 1600) (3200, 3200) :=
  (chain (chain (chain (chain (chain segOrder1600 segOrder1650) (chain segOrder1700 segOrder1750)) (chain (chain segOrder1800 segOrder1850) (chain segOrder1900 segOrder1950))) (chain (chain (chain segOrder2000 segOrder2050) (chain segOrder2100 segOrder2150)) (chain (chain segOrder2200 segOrder2250) (chain segOrder2300 segOrder2350)))) (chain (chain (chain (chain segOrder2400 segOrder2450) (chain segOrder2500 segOrder2550)) (chain (chain segOrder2600 segOrder2650) (chain segOrder2700 segOrder2750))) (chain (chain (chain segOrder2800 segOrder2850) (chain segOrder2900 segOrder2950)) (chain (chain segOrder3000 segOrder3050) (chain segOrder3100 segOrder3150)))))

#print axioms blockOrder1600
end Latch
