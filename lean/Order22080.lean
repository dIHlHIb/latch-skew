import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segOrder22080 :
    Part (aligned 1280 true 413) 50 22080 (5267748717, 5372) (5400193657, 5385) := ⟨by decide +kernel⟩

private theorem segOrder22130 :
    Part (aligned 1280 true 413) 50 22130 (5400193657, 5385) (5531008633, 5397) := ⟨by decide +kernel⟩

private theorem segOrder22180 :
    Part (aligned 1280 true 413) 50 22180 (5531008633, 5397) (5660217407, 5410) := ⟨by decide +kernel⟩

private theorem segOrder22230 :
    Part (aligned 1280 true 413) 50 22230 (5660217407, 5410) (5787843302, 5422) := ⟨by decide +kernel⟩

private theorem segOrder22280 :
    Part (aligned 1280 true 413) 50 22280 (5787843302, 5422) (5913909235, 5434) := ⟨by decide +kernel⟩

private theorem segOrder22330 :
    Part (aligned 1280 true 413) 50 22330 (5913909235, 5434) (6038437701, 5446) := ⟨by decide +kernel⟩

private theorem segOrder22380 :
    Part (aligned 1280 true 413) 50 22380 (6038437701, 5446) (6161450812, 5458) := ⟨by decide +kernel⟩

private theorem segOrder22430 :
    Part (aligned 1280 true 413) 50 22430 (6161450812, 5458) (6282970275, 5470) := ⟨by decide +kernel⟩

private theorem segOrder22480 :
    Part (aligned 1280 true 413) 50 22480 (6282970275, 5470) (6403017421, 5482) := ⟨by decide +kernel⟩

private theorem segOrder22530 :
    Part (aligned 1280 true 413) 50 22530 (6403017421, 5482) (6521613201, 5494) := ⟨by decide +kernel⟩

private theorem segOrder22580 :
    Part (aligned 1280 true 413) 50 22580 (6521613201, 5494) (6638778205, 5505) := ⟨by decide +kernel⟩

private theorem segOrder22630 :
    Part (aligned 1280 true 413) 50 22630 (6638778205, 5505) (6754532666, 5517) := ⟨by decide +kernel⟩

private theorem segOrder22680 :
    Part (aligned 1280 true 413) 50 22680 (6754532666, 5517) (6868896455, 5528) := ⟨by decide +kernel⟩

private theorem segOrder22730 :
    Part (aligned 1280 true 413) 50 22730 (6868896455, 5528) (6981889109, 5540) := ⟨by decide +kernel⟩

private theorem segOrder22780 :
    Part (aligned 1280 true 413) 50 22780 (6981889109, 5540) (7093529828, 5551) := ⟨by decide +kernel⟩

private theorem segOrder22830 :
    Part (aligned 1280 true 413) 50 22830 (7093529828, 5551) (7203837484, 5562) := ⟨by decide +kernel⟩

private theorem segOrder22880 :
    Part (aligned 1280 true 413) 50 22880 (7203837484, 5562) (7312830627, 5573) := ⟨by decide +kernel⟩

private theorem segOrder22930 :
    Part (aligned 1280 true 413) 50 22930 (7312830627, 5573) (7420527486, 5584) := ⟨by decide +kernel⟩

private theorem segOrder22980 :
    Part (aligned 1280 true 413) 50 22980 (7420527486, 5584) (7526945988, 5595) := ⟨by decide +kernel⟩

private theorem segOrder23030 :
    Part (aligned 1280 true 413) 50 23030 (7526945988, 5595) (7632103759, 5606) := ⟨by decide +kernel⟩

private theorem segOrder23080 :
    Part (aligned 1280 true 413) 50 23080 (7632103759, 5606) (7736018118, 5617) := ⟨by decide +kernel⟩

private theorem segOrder23130 :
    Part (aligned 1280 true 413) 50 23130 (7736018118, 5617) (7838706109, 5627) := ⟨by decide +kernel⟩

private theorem segOrder23180 :
    Part (aligned 1280 true 413) 50 23180 (7838706109, 5627) (7940184488, 5638) := ⟨by decide +kernel⟩

private theorem segOrder23230 :
    Part (aligned 1280 true 413) 50 23230 (7940184488, 5638) (8040469723, 5648) := ⟨by decide +kernel⟩

private theorem segOrder23280 :
    Part (aligned 1280 true 413) 50 23280 (8040469723, 5648) (8139578023, 5659) := ⟨by decide +kernel⟩

private theorem segOrder23330 :
    Part (aligned 1280 true 413) 50 23330 (8139578023, 5659) (8237525323, 5669) := ⟨by decide +kernel⟩

private theorem segOrder23380 :
    Part (aligned 1280 true 413) 50 23380 (8237525323, 5669) (8334327300, 5679) := ⟨by decide +kernel⟩

private theorem segOrder23430 :
    Part (aligned 1280 true 413) 50 23430 (8334327300, 5679) (8429999369, 5690) := ⟨by decide +kernel⟩

private theorem segOrder23480 :
    Part (aligned 1280 true 413) 50 23480 (8429999369, 5690) (8524556701, 5700) := ⟨by decide +kernel⟩

private theorem segOrder23530 :
    Part (aligned 1280 true 413) 50 23530 (8524556701, 5700) (8618014220, 5710) := ⟨by decide +kernel⟩

private theorem segOrder23580 :
    Part (aligned 1280 true 413) 50 23580 (8618014220, 5710) (8710386602, 5719) := ⟨by decide +kernel⟩

private theorem segOrder23630 :
    Part (aligned 1280 true 413) 50 23630 (8710386602, 5719) (8801688300, 5729) := ⟨by decide +kernel⟩

theorem blockOrder22080 :
    Part (aligned 1280 true 413) 1600 22080 (5267748717, 5372) (8801688300, 5729) :=
  (chain (chain (chain (chain (chain segOrder22080 segOrder22130) (chain segOrder22180 segOrder22230)) (chain (chain segOrder22280 segOrder22330) (chain segOrder22380 segOrder22430))) (chain (chain (chain segOrder22480 segOrder22530) (chain segOrder22580 segOrder22630)) (chain (chain segOrder22680 segOrder22730) (chain segOrder22780 segOrder22830)))) (chain (chain (chain (chain segOrder22880 segOrder22930) (chain segOrder22980 segOrder23030)) (chain (chain segOrder23080 segOrder23130) (chain segOrder23180 segOrder23230))) (chain (chain (chain segOrder23280 segOrder23330) (chain segOrder23380 segOrder23430)) (chain (chain segOrder23480 segOrder23530) (chain segOrder23580 segOrder23630)))))

#print axioms blockOrder22080
end Latch
