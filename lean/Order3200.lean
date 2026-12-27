import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segOrder3200 :
    Part (aligned 1280 true 413) 50 3200 (3200, 3200) (3250, 3250) := ⟨by decide +kernel⟩

private theorem segOrder3250 :
    Part (aligned 1280 true 413) 50 3250 (3250, 3250) (3300, 3300) := ⟨by decide +kernel⟩

private theorem segOrder3300 :
    Part (aligned 1280 true 413) 50 3300 (3300, 3300) (3350, 3350) := ⟨by decide +kernel⟩

private theorem segOrder3350 :
    Part (aligned 1280 true 413) 50 3350 (3350, 3350) (3400, 3400) := ⟨by decide +kernel⟩

private theorem segOrder3400 :
    Part (aligned 1280 true 413) 50 3400 (3400, 3400) (3450, 3450) := ⟨by decide +kernel⟩

private theorem segOrder3450 :
    Part (aligned 1280 true 413) 50 3450 (3450, 3450) (3500, 3500) := ⟨by decide +kernel⟩

private theorem segOrder3500 :
    Part (aligned 1280 true 413) 50 3500 (3500, 3500) (3550, 3550) := ⟨by decide +kernel⟩

private theorem segOrder3550 :
    Part (aligned 1280 true 413) 50 3550 (3550, 3550) (3600, 3600) := ⟨by decide +kernel⟩

private theorem segOrder3600 :
    Part (aligned 1280 true 413) 50 3600 (3600, 3600) (3650, 3650) := ⟨by decide +kernel⟩

private theorem segOrder3650 :
    Part (aligned 1280 true 413) 50 3650 (3650, 3650) (3687, 3700) := ⟨by decide +kernel⟩

private theorem segOrder3700 :
    Part (aligned 1280 true 413) 50 3700 (3687, 3700) (3687, 3750) := ⟨by decide +kernel⟩

private theorem segOrder3750 :
    Part (aligned 1280 true 413) 50 3750 (3687, 3750) (3687, 3800) := ⟨by decide +kernel⟩

private theorem segOrder3800 :
    Part (aligned 1280 true 413) 50 3800 (3687, 3800) (3687, 3850) := ⟨by decide +kernel⟩

private theorem segOrder3850 :
    Part (aligned 1280 true 413) 50 3850 (3687, 3850) (3687, 3900) := ⟨by decide +kernel⟩

private theorem segOrder3900 :
    Part (aligned 1280 true 413) 50 3900 (3687, 3900) (3687, 3950) := ⟨by decide +kernel⟩

private theorem segOrder3950 :
    Part (aligned 1280 true 413) 50 3950 (3687, 3950) (3687, 4000) := ⟨by decide +kernel⟩

private theorem segOrder4000 :
    Part (aligned 1280 true 413) 50 4000 (3687, 4000) (3687, 4050) := ⟨by decide +kernel⟩

private theorem segOrder4050 :
    Part (aligned 1280 true 413) 50 4050 (3687, 4050) (3687, 4100) := ⟨by decide +kernel⟩

private theorem segOrder4100 :
    Part (aligned 1280 true 413) 50 4100 (3687, 4100) (3687, 4150) := ⟨by decide +kernel⟩

private theorem segOrder4150 :
    Part (aligned 1280 true 413) 50 4150 (3687, 4150) (3687, 4200) := ⟨by decide +kernel⟩

private theorem segOrder4200 :
    Part (aligned 1280 true 413) 50 4200 (3687, 4200) (3687, 4250) := ⟨by decide +kernel⟩

private theorem segOrder4250 :
    Part (aligned 1280 true 413) 50 4250 (3687, 4250) (3687, 4300) := ⟨by decide +kernel⟩

private theorem segOrder4300 :
    Part (aligned 1280 true 413) 50 4300 (3687, 4300) (3687, 4350) := ⟨by decide +kernel⟩

private theorem segOrder4350 :
    Part (aligned 1280 true 413) 50 4350 (3687, 4350) (3687, 4400) := ⟨by decide +kernel⟩

private theorem segOrder4400 :
    Part (aligned 1280 true 413) 50 4400 (3687, 4400) (3687, 4450) := ⟨by decide +kernel⟩

private theorem segOrder4450 :
    Part (aligned 1280 true 413) 50 4450 (3687, 4450) (3687, 4500) := ⟨by decide +kernel⟩

private theorem segOrder4500 :
    Part (aligned 1280 true 413) 50 4500 (3687, 4500) (3687, 4550) := ⟨by decide +kernel⟩

private theorem segOrder4550 :
    Part (aligned 1280 true 413) 50 4550 (3687, 4550) (3687, 4600) := ⟨by decide +kernel⟩

private theorem segOrder4600 :
    Part (aligned 1280 true 413) 50 4600 (3687, 4600) (3687, 4650) := ⟨by decide +kernel⟩

private theorem segOrder4650 :
    Part (aligned 1280 true 413) 50 4650 (3687, 4650) (3687, 4700) := ⟨by decide +kernel⟩

private theorem segOrder4700 :
    Part (aligned 1280 true 413) 50 4700 (3687, 4700) (3687, 4750) := ⟨by decide +kernel⟩

private theorem segOrder4750 :
    Part (aligned 1280 true 413) 50 4750 (3687, 4750) (3687, 4800) := ⟨by decide +kernel⟩

theorem blockOrder3200 :
    Part (aligned 1280 true 413) 1600 3200 (3200, 3200) (3687, 4800) :=
  (chain (chain (chain (chain (chain segOrder3200 segOrder3250) (chain segOrder3300 segOrder3350)) (chain (chain segOrder3400 segOrder3450) (chain segOrder3500 segOrder3550))) (chain (chain (chain segOrder3600 segOrder3650) (chain segOrder3700 segOrder3750)) (chain (chain segOrder3800 segOrder3850) (chain segOrder3900 segOrder3950)))) (chain (chain (chain (chain segOrder4000 segOrder4050) (chain segOrder4100 segOrder4150)) (chain (chain segOrder4200 segOrder4250) (chain segOrder4300 segOrder4350))) (chain (chain (chain segOrder4400 segOrder4450) (chain segOrder4500 segOrder4550)) (chain (chain segOrder4600 segOrder4650) (chain segOrder4700 segOrder4750)))))

#print axioms blockOrder3200
end Latch
