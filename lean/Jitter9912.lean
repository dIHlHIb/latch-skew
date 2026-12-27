import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter9912 :
    Part jitter 50 9912 (49090767535, 45135722698) (49021423967, 45205660205) := ⟨by decide +kernel⟩

private theorem segJitter9962 :
    Part jitter 50 9962 (49021423967, 45205660205) (48953697339, 45273995199) := ⟨by decide +kernel⟩

private theorem segJitter10012 :
    Part jitter 50 10012 (48953697339, 45273995199) (48887549603, 45340766033) := ⟨by decide +kernel⟩

private theorem segJitter10062 :
    Part jitter 50 10062 (48887549603, 45340766033) (48822943678, 45406010113) := ⟨by decide +kernel⟩

private theorem segJitter10112 :
    Part jitter 50 10112 (48822943678, 45406010113) (48759843406, 45469763927) := ⟨by decide +kernel⟩

private theorem segJitter10162 :
    Part jitter 50 10162 (48759843406, 45469763927) (48698213538, 45532063061) := ⟨by decide +kernel⟩

private theorem segJitter10212 :
    Part jitter 50 10212 (48698213538, 45532063061) (48638019695, 45592942234) := ⟨by decide +kernel⟩

private theorem segJitter10262 :
    Part jitter 50 10262 (48638019695, 45592942234) (48579228363, 45652435317) := ⟨by decide +kernel⟩

private theorem segJitter10312 :
    Part jitter 50 10312 (48579228363, 45652435317) (48521806866, 45710575354) := ⟨by decide +kernel⟩

private theorem segJitter10362 :
    Part jitter 50 10362 (48521806866, 45710575354) (48465723328, 45767394579) := ⟨by decide +kernel⟩

private theorem segJitter10412 :
    Part jitter 50 10412 (48465723328, 45767394579) (48410946676, 45822924448) := ⟨by decide +kernel⟩

private theorem segJitter10462 :
    Part jitter 50 10462 (48410946676, 45822924448) (48357446602, 45877195663) := ⟨by decide +kernel⟩

private theorem segJitter10512 :
    Part jitter 50 10512 (48357446602, 45877195663) (48305193548, 45930238169) := ⟨by decide +kernel⟩

private theorem segJitter10562 :
    Part jitter 50 10562 (48305193548, 45930238169) (48254158692, 45982081205) := ⟨by decide +kernel⟩

private theorem segJitter10612 :
    Part jitter 50 10612 (48254158692, 45982081205) (48204313921, 46032753301) := ⟨by decide +kernel⟩

private theorem segJitter10662 :
    Part jitter 50 10662 (48204313921, 46032753301) (48155631814, 46082282302) := ⟨by decide +kernel⟩

private theorem segJitter10712 :
    Part jitter 50 10712 (48155631814, 46082282302) (48108085629, 46130695385) := ⟨by decide +kernel⟩

private theorem segJitter10762 :
    Part jitter 50 10762 (48108085629, 46130695385) (48061649281, 46178019083) := ⟨by decide +kernel⟩

private theorem segJitter10812 :
    Part jitter 50 10812 (48061649281, 46178019083) (48016297324, 46224279297) := ⟨by decide +kernel⟩

private theorem segJitter10862 :
    Part jitter 50 10862 (48016297324, 46224279297) (47972004947, 46269501313) := ⟨by decide +kernel⟩

private theorem segJitter10912 :
    Part jitter 50 10912 (47972004947, 46269501313) (47928747944, 46313709816) := ⟨by decide +kernel⟩

private theorem segJitter10962 :
    Part jitter 50 10962 (47928747944, 46313709816) (47886502697, 46356928912) := ⟨by decide +kernel⟩

private theorem segJitter11012 :
    Part jitter 50 11012 (47886502697, 46356928912) (47845246176, 46399182129) := ⟨by decide +kernel⟩

private theorem segJitter11062 :
    Part jitter 50 11062 (47845246176, 46399182129) (47804955921, 46440492460) := ⟨by decide +kernel⟩

private theorem segJitter11112 :
    Part jitter 50 11112 (47804955921, 46440492460) (47765610004, 46480882336) := ⟨by decide +kernel⟩

private theorem segJitter11162 :
    Part jitter 50 11162 (47765610004, 46480882336) (47727187056, 46520373683) := ⟨by decide +kernel⟩

private theorem segJitter11212 :
    Part jitter 50 11212 (47727187056, 46520373683) (47689666223, 46558987900) := ⟨by decide +kernel⟩

private theorem segJitter11262 :
    Part jitter 50 11262 (47689666223, 46558987900) (47653027157, 46596745900) := ⟨by decide +kernel⟩

private theorem segJitter11312 :
    Part jitter 50 11312 (47653027157, 46596745900) (47617250019, 46633668099) := ⟨by decide +kernel⟩

private theorem segJitter11362 :
    Part jitter 50 11362 (47617250019, 46633668099) (47582315447, 46669774449) := ⟨by decide +kernel⟩

private theorem segJitter11412 :
    Part jitter 50 11412 (47582315447, 46669774449) (47548204560, 46705084439) := ⟨by decide +kernel⟩

private theorem segJitter11462 :
    Part jitter 50 11462 (47548204560, 46705084439) (47514898933, 46739617111) := ⟨by decide +kernel⟩

theorem blockJitter9912 :
    Part jitter 1600 9912 (49090767535, 45135722698) (47514898933, 46739617111) :=
  (chain (chain (chain (chain (chain segJitter9912 segJitter9962) (chain segJitter10012 segJitter10062)) (chain (chain segJitter10112 segJitter10162) (chain segJitter10212 segJitter10262))) (chain (chain (chain segJitter10312 segJitter10362) (chain segJitter10412 segJitter10462)) (chain (chain segJitter10512 segJitter10562) (chain segJitter10612 segJitter10662)))) (chain (chain (chain (chain segJitter10712 segJitter10762) (chain segJitter10812 segJitter10862)) (chain (chain segJitter10912 segJitter10962) (chain segJitter11012 segJitter11062))) (chain (chain (chain segJitter11112 segJitter11162) (chain segJitter11212 segJitter11262)) (chain (chain segJitter11312 segJitter11362) (chain segJitter11412 segJitter11462)))))

#print axioms blockJitter9912
end Latch
