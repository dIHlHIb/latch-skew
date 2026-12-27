import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter14712 :
    Part jitter 50 14712 (46480388974, 47954306850) (46475437988, 47964668350) := ⟨by decide +kernel⟩

private theorem segJitter14762 :
    Part jitter 50 14762 (46475437988, 47964668350) (46470721791, 47974919547) := ⟨by decide +kernel⟩

private theorem segJitter14812 :
    Part jitter 50 14812 (46470721791, 47974919547) (46466237908, 47985065779) := ⟨by decide +kernel⟩

private theorem segJitter14862 :
    Part jitter 50 14862 (46466237908, 47985065779) (46461983981, 47995112323) := ⟨by decide +kernel⟩

private theorem segJitter14912 :
    Part jitter 50 14912 (46461983981, 47995112323) (46457957785, 48005064408) := ⟨by decide +kernel⟩

private theorem segJitter14962 :
    Part jitter 50 14962 (46457957785, 48005064408) (46454157199, 48014927209) := ⟨by decide +kernel⟩

private theorem segJitter15012 :
    Part jitter 50 15012 (46454157199, 48014927209) (46450580228, 48024705865) := ⟨by decide +kernel⟩

private theorem segJitter15062 :
    Part jitter 50 15062 (46450580228, 48024705865) (46447224987, 48034405453) := ⟨by decide +kernel⟩

private theorem segJitter15112 :
    Part jitter 50 15112 (46447224987, 48034405453) (46444089714, 48044031021) := ⟨by decide +kernel⟩

private theorem segJitter15162 :
    Part jitter 50 15162 (46444089714, 48044031021) (46441172765, 48053587565) := ⟨by decide +kernel⟩

private theorem segJitter15212 :
    Part jitter 50 15212 (46441172765, 48053587565) (46438472601, 48063080063) := ⟨by decide +kernel⟩

private theorem segJitter15262 :
    Part jitter 50 15262 (46438472601, 48063080063) (46435987802, 48072513439) := ⟨by decide +kernel⟩

private theorem segJitter15312 :
    Part jitter 50 15312 (46435987802, 48072513439) (46433717053, 48081892598) := ⟨by decide +kernel⟩

private theorem segJitter15362 :
    Part jitter 50 15362 (46433717053, 48081892598) (46431659159, 48091222413) := ⟨by decide +kernel⟩

private theorem segJitter15412 :
    Part jitter 50 15412 (46431659159, 48091222413) (46429813028, 48100507723) := ⟨by decide +kernel⟩

private theorem segJitter15462 :
    Part jitter 50 15462 (46429813028, 48100507723) (46428177686, 48109753356) := ⟨by decide +kernel⟩

private theorem segJitter15512 :
    Part jitter 50 15512 (46428177686, 48109753356) (46426752266, 48118964115) := ⟨by decide +kernel⟩

private theorem segJitter15562 :
    Part jitter 50 15562 (46426752266, 48118964115) (46425536008, 48128144779) := ⟨by decide +kernel⟩

private theorem segJitter15612 :
    Part jitter 50 15612 (46425536008, 48128144779) (46424528262, 48137300114) := ⟨by decide +kernel⟩

private theorem segJitter15662 :
    Part jitter 50 15662 (46424528262, 48137300114) (46423728487, 48146434873) := ⟨by decide +kernel⟩

private theorem segJitter15712 :
    Part jitter 50 15712 (46423728487, 48146434873) (46423136254, 48155553797) := ⟨by decide +kernel⟩

private theorem segJitter15762 :
    Part jitter 50 15762 (46423136254, 48155553797) (46422751230, 48164661616) := ⟨by decide +kernel⟩

private theorem segJitter15812 :
    Part jitter 50 15812 (46422751230, 48164661616) (46422573199, 48173763063) := ⟨by decide +kernel⟩

private theorem segJitter15862 :
    Part jitter 50 15862 (46422573199, 48173763063) (46422602021, 48182862836) := ⟨by decide +kernel⟩

private theorem segJitter15912 :
    Part jitter 50 15912 (46422602021, 48182862836) (46422837705, 48191965584) := ⟨by decide +kernel⟩

private theorem segJitter15962 :
    Part jitter 50 15962 (46422837705, 48191965584) (46423280370, 48201076024) := ⟨by decide +kernel⟩

private theorem segJitter16012 :
    Part jitter 50 16012 (46423280370, 48201076024) (46423930224, 48210198880) := ⟨by decide +kernel⟩

private theorem segJitter16062 :
    Part jitter 50 16062 (46423930224, 48210198880) (46424787586, 48219338887) := ⟨by decide +kernel⟩

private theorem segJitter16112 :
    Part jitter 50 16112 (46424787586, 48219338887) (46425852879, 48228500782) := ⟨by decide +kernel⟩

private theorem segJitter16162 :
    Part jitter 50 16162 (46425852879, 48228500782) (46427126634, 48237689322) := ⟨by decide +kernel⟩

private theorem segJitter16212 :
    Part jitter 50 16212 (46427126634, 48237689322) (46428609492, 48246909266) := ⟨by decide +kernel⟩

private theorem segJitter16262 :
    Part jitter 50 16262 (46428609492, 48246909266) (46430302206, 48256165399) := ⟨by decide +kernel⟩

theorem blockJitter14712 :
    Part jitter 1600 14712 (46480388974, 47954306850) (46430302206, 48256165399) :=
  (chain (chain (chain (chain (chain segJitter14712 segJitter14762) (chain segJitter14812 segJitter14862)) (chain (chain segJitter14912 segJitter14962) (chain segJitter15012 segJitter15062))) (chain (chain (chain segJitter15112 segJitter15162) (chain segJitter15212 segJitter15262)) (chain (chain segJitter15312 segJitter15362) (chain segJitter15412 segJitter15462)))) (chain (chain (chain (chain segJitter15512 segJitter15562) (chain segJitter15612 segJitter15662)) (chain (chain segJitter15712 segJitter15762) (chain segJitter15812 segJitter15862))) (chain (chain (chain segJitter15912 segJitter15962) (chain segJitter16012 segJitter16062)) (chain (chain segJitter16112 segJitter16162) (chain segJitter16212 segJitter16262)))))

#print axioms blockJitter14712
end Latch
