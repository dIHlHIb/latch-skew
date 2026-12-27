import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter17912 :
    Part jitter 50 17912 (46605659154, 48601887516) (46615447596, 48615278226) := ⟨by decide +kernel⟩

private theorem segJitter17962 :
    Part jitter 50 17962 (46615447596, 48615278226) (46625541672, 48628896141) := ⟨by decide +kernel⟩

private theorem segJitter18012 :
    Part jitter 50 18012 (46625541672, 48628896141) (46635946564, 48642748329) := ⟨by decide +kernel⟩

private theorem segJitter18062 :
    Part jitter 50 18062 (46635946564, 48642748329) (46646667616, 48656841981) := ⟨by decide +kernel⟩

private theorem segJitter18112 :
    Part jitter 50 18112 (46646667616, 48656841981) (46657710324, 48671184412) := ⟨by decide +kernel⟩

private theorem segJitter18162 :
    Part jitter 50 18162 (46657710324, 48671184412) (46669080360, 48685783070) := ⟨by decide +kernel⟩

private theorem segJitter18212 :
    Part jitter 50 18212 (46669080360, 48685783070) (46680783552, 48700645535) := ⟨by decide +kernel⟩

private theorem segJitter18262 :
    Part jitter 50 18262 (46680783552, 48700645535) (46692825906, 48715779522) := ⟨by decide +kernel⟩

private theorem segJitter18312 :
    Part jitter 50 18312 (46692825906, 48715779522) (46705213603, 48731192896) := ⟨by decide +kernel⟩

private theorem segJitter18362 :
    Part jitter 50 18362 (46705213603, 48731192896) (46717952995, 48746893660) := ⟨by decide +kernel⟩

private theorem segJitter18412 :
    Part jitter 50 18412 (46717952995, 48746893660) (46731050615, 48762889971) := ⟨by decide +kernel⟩

private theorem segJitter18462 :
    Part jitter 50 18462 (46731050615, 48762889971) (46744513183, 48779190142) := ⟨by decide +kernel⟩

private theorem segJitter18512 :
    Part jitter 50 18512 (46744513183, 48779190142) (46758347605, 48795802643) := ⟨by decide +kernel⟩

private theorem segJitter18562 :
    Part jitter 50 18562 (46758347605, 48795802643) (46772560967, 48812736104) := ⟨by decide +kernel⟩

private theorem segJitter18612 :
    Part jitter 50 18612 (46772560967, 48812736104) (46787160562, 48829999332) := ⟨by decide +kernel⟩

private theorem segJitter18662 :
    Part jitter 50 18662 (46787160562, 48829999332) (46802153871, 48847601298) := ⟨by decide +kernel⟩

private theorem segJitter18712 :
    Part jitter 50 18712 (46802153871, 48847601298) (46817548577, 48865551156) := ⟨by decide +kernel⟩

private theorem segJitter18762 :
    Part jitter 50 18762 (46817548577, 48865551156) (46833352576, 48883858237) := ⟨by decide +kernel⟩

private theorem segJitter18812 :
    Part jitter 50 18812 (46833352576, 48883858237) (46849573953, 48902532061) := ⟨by decide +kernel⟩

private theorem segJitter18862 :
    Part jitter 50 18862 (46849573953, 48902532061) (46866221033, 48921582349) := ⟨by decide +kernel⟩

private theorem segJitter18912 :
    Part jitter 50 18912 (46866221033, 48921582349) (46883302338, 48941019005) := ⟨by decide +kernel⟩

private theorem segJitter18962 :
    Part jitter 50 18962 (46883302338, 48941019005) (46900826618, 48960852145) := ⟨by decide +kernel⟩

private theorem segJitter19012 :
    Part jitter 50 19012 (46900826618, 48960852145) (46918802844, 48981092092) := ⟨by decide +kernel⟩

private theorem segJitter19062 :
    Part jitter 50 19062 (46918802844, 48981092092) (46937240217, 49001749381) := ⟨by decide +kernel⟩

private theorem segJitter19112 :
    Part jitter 50 19112 (46937240217, 49001749381) (46956148179, 49022834766) := ⟨by decide +kernel⟩

private theorem segJitter19162 :
    Part jitter 50 19162 (46956148179, 49022834766) (46975536414, 49044359228) := ⟨by decide +kernel⟩

private theorem segJitter19212 :
    Part jitter 50 19212 (46975536414, 49044359228) (46995414836, 49066333976) := ⟨by decide +kernel⟩

private theorem segJitter19262 :
    Part jitter 50 19262 (46995414836, 49066333976) (47015793620, 49088770459) := ⟨by decide +kernel⟩

private theorem segJitter19312 :
    Part jitter 50 19312 (47015793620, 49088770459) (47036683182, 49111680362) := ⟨by decide +kernel⟩

private theorem segJitter19362 :
    Part jitter 50 19362 (47036683182, 49111680362) (47058094211, 49135075631) := ⟨by decide +kernel⟩

private theorem segJitter19412 :
    Part jitter 50 19412 (47058094211, 49135075631) (47080037654, 49158968455) := ⟨by decide +kernel⟩

private theorem segJitter19462 :
    Part jitter 50 19462 (47080037654, 49158968455) (47102524732, 49183371294) := ⟨by decide +kernel⟩

theorem blockJitter17912 :
    Part jitter 1600 17912 (46605659154, 48601887516) (47102524732, 49183371294) :=
  (chain (chain (chain (chain (chain segJitter17912 segJitter17962) (chain segJitter18012 segJitter18062)) (chain (chain segJitter18112 segJitter18162) (chain segJitter18212 segJitter18262))) (chain (chain (chain segJitter18312 segJitter18362) (chain segJitter18412 segJitter18462)) (chain (chain segJitter18512 segJitter18562) (chain segJitter18612 segJitter18662)))) (chain (chain (chain (chain segJitter18712 segJitter18762) (chain segJitter18812 segJitter18862)) (chain (chain segJitter18912 segJitter18962) (chain segJitter19012 segJitter19062))) (chain (chain (chain segJitter19112 segJitter19162) (chain segJitter19212 segJitter19262)) (chain (chain segJitter19312 segJitter19362) (chain segJitter19412 segJitter19462)))))

#print axioms blockJitter17912
end Latch
