import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segOrder0 :
    Part (aligned 1280 true 413) 50 0 (0, 0) (50, 50) := ⟨by decide +kernel⟩

private theorem segOrder50 :
    Part (aligned 1280 true 413) 50 50 (50, 50) (100, 100) := ⟨by decide +kernel⟩

private theorem segOrder100 :
    Part (aligned 1280 true 413) 50 100 (100, 100) (150, 150) := ⟨by decide +kernel⟩

private theorem segOrder150 :
    Part (aligned 1280 true 413) 50 150 (150, 150) (200, 200) := ⟨by decide +kernel⟩

private theorem segOrder200 :
    Part (aligned 1280 true 413) 50 200 (200, 200) (250, 250) := ⟨by decide +kernel⟩

private theorem segOrder250 :
    Part (aligned 1280 true 413) 50 250 (250, 250) (300, 300) := ⟨by decide +kernel⟩

private theorem segOrder300 :
    Part (aligned 1280 true 413) 50 300 (300, 300) (350, 350) := ⟨by decide +kernel⟩

private theorem segOrder350 :
    Part (aligned 1280 true 413) 50 350 (350, 350) (400, 400) := ⟨by decide +kernel⟩

private theorem segOrder400 :
    Part (aligned 1280 true 413) 50 400 (400, 400) (450, 450) := ⟨by decide +kernel⟩

private theorem segOrder450 :
    Part (aligned 1280 true 413) 50 450 (450, 450) (500, 500) := ⟨by decide +kernel⟩

private theorem segOrder500 :
    Part (aligned 1280 true 413) 50 500 (500, 500) (550, 550) := ⟨by decide +kernel⟩

private theorem segOrder550 :
    Part (aligned 1280 true 413) 50 550 (550, 550) (600, 600) := ⟨by decide +kernel⟩

private theorem segOrder600 :
    Part (aligned 1280 true 413) 50 600 (600, 600) (650, 650) := ⟨by decide +kernel⟩

private theorem segOrder650 :
    Part (aligned 1280 true 413) 50 650 (650, 650) (700, 700) := ⟨by decide +kernel⟩

private theorem segOrder700 :
    Part (aligned 1280 true 413) 50 700 (700, 700) (750, 750) := ⟨by decide +kernel⟩

private theorem segOrder750 :
    Part (aligned 1280 true 413) 50 750 (750, 750) (800, 800) := ⟨by decide +kernel⟩

private theorem segOrder800 :
    Part (aligned 1280 true 413) 50 800 (800, 800) (850, 850) := ⟨by decide +kernel⟩

private theorem segOrder850 :
    Part (aligned 1280 true 413) 50 850 (850, 850) (900, 900) := ⟨by decide +kernel⟩

private theorem segOrder900 :
    Part (aligned 1280 true 413) 50 900 (900, 900) (950, 950) := ⟨by decide +kernel⟩

private theorem segOrder950 :
    Part (aligned 1280 true 413) 50 950 (950, 950) (1000, 1000) := ⟨by decide +kernel⟩

private theorem segOrder1000 :
    Part (aligned 1280 true 413) 50 1000 (1000, 1000) (1050, 1050) := ⟨by decide +kernel⟩

private theorem segOrder1050 :
    Part (aligned 1280 true 413) 50 1050 (1050, 1050) (1100, 1100) := ⟨by decide +kernel⟩

private theorem segOrder1100 :
    Part (aligned 1280 true 413) 50 1100 (1100, 1100) (1150, 1150) := ⟨by decide +kernel⟩

private theorem segOrder1150 :
    Part (aligned 1280 true 413) 50 1150 (1150, 1150) (1200, 1200) := ⟨by decide +kernel⟩

private theorem segOrder1200 :
    Part (aligned 1280 true 413) 50 1200 (1200, 1200) (1250, 1250) := ⟨by decide +kernel⟩

private theorem segOrder1250 :
    Part (aligned 1280 true 413) 50 1250 (1250, 1250) (1300, 1300) := ⟨by decide +kernel⟩

private theorem segOrder1300 :
    Part (aligned 1280 true 413) 50 1300 (1300, 1300) (1350, 1350) := ⟨by decide +kernel⟩

private theorem segOrder1350 :
    Part (aligned 1280 true 413) 50 1350 (1350, 1350) (1400, 1400) := ⟨by decide +kernel⟩

private theorem segOrder1400 :
    Part (aligned 1280 true 413) 50 1400 (1400, 1400) (1450, 1450) := ⟨by decide +kernel⟩

private theorem segOrder1450 :
    Part (aligned 1280 true 413) 50 1450 (1450, 1450) (1500, 1500) := ⟨by decide +kernel⟩

private theorem segOrder1500 :
    Part (aligned 1280 true 413) 50 1500 (1500, 1500) (1550, 1550) := ⟨by decide +kernel⟩

private theorem segOrder1550 :
    Part (aligned 1280 true 413) 50 1550 (1550, 1550) (1600, 1600) := ⟨by decide +kernel⟩

theorem blockOrder0 :
    Part (aligned 1280 true 413) 1600 0 (0, 0) (1600, 1600) :=
  (chain (chain (chain (chain (chain segOrder0 segOrder50) (chain segOrder100 segOrder150)) (chain (chain segOrder200 segOrder250) (chain segOrder300 segOrder350))) (chain (chain (chain segOrder400 segOrder450) (chain segOrder500 segOrder550)) (chain (chain segOrder600 segOrder650) (chain segOrder700 segOrder750)))) (chain (chain (chain (chain segOrder800 segOrder850) (chain segOrder900 segOrder950)) (chain (chain segOrder1000 segOrder1050) (chain segOrder1100 segOrder1150))) (chain (chain (chain segOrder1200 segOrder1250) (chain segOrder1300 segOrder1350)) (chain (chain segOrder1400 segOrder1450) (chain segOrder1500 segOrder1550)))))

#print axioms blockOrder0
end Latch
