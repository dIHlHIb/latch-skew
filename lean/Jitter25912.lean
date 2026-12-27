import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter25912 :
    Part jitter 50 25912 (64587877447, 67853125609) (65012463930, 68320504068) := ⟨by decide +kernel⟩

private theorem segJitter25962 :
    Part jitter 50 25962 (65012463930, 68320504068) (65447557630, 68799277156) := ⟨by decide +kernel⟩

private theorem segJitter26012 :
    Part jitter 50 26012 (65447557630, 68799277156) (65893005951, 69289149968) := ⟨by decide +kernel⟩

private theorem segJitter26062 :
    Part jitter 50 26062 (65893005951, 69289149968) (66348620930, 69789783509) := ⟨by decide +kernel⟩

private theorem segJitter26112 :
    Part jitter 50 26112 (66348620930, 69789783509) (66814178485, 70300794346) := ⟨by decide +kernel⟩

private theorem segJitter26162 :
    Part jitter 50 26162 (66814178485, 70300794346) (67289417942, 70821754624) := ⟨by decide +kernel⟩

private theorem segJitter26212 :
    Part jitter 50 26212 (67289417942, 70821754624) (67774041772, 71352192362) := ⟨by decide +kernel⟩

private theorem segJitter26262 :
    Part jitter 50 26262 (67774041772, 71352192362) (68267715595, 71891592254) := ⟨by decide +kernel⟩

private theorem segJitter26312 :
    Part jitter 50 26312 (68267715595, 71891592254) (68770068502, 72439396707) := ⟨by decide +kernel⟩

private theorem segJitter26362 :
    Part jitter 50 26362 (68770068502, 72439396707) (69280693592, 72995007355) := ⟨by decide +kernel⟩

private theorem segJitter26412 :
    Part jitter 50 26412 (69280693592, 72995007355) (69799148881, 73557786933) := ⟨by decide +kernel⟩

private theorem segJitter26462 :
    Part jitter 50 26462 (69799148881, 73557786933) (70324958471, 74127061548) := ⟨by decide +kernel⟩

private theorem segJitter26512 :
    Part jitter 50 26512 (70324958471, 74127061548) (70857614000, 74702123337) := ⟨by decide +kernel⟩

private theorem segJitter26562 :
    Part jitter 50 26562 (70857614000, 74702123337) (71396576455, 75282233435) := ⟨by decide +kernel⟩

private theorem segJitter26612 :
    Part jitter 50 26612 (71396576455, 75282233435) (71941278203, 75866625379) := ⟨by decide +kernel⟩

private theorem segJitter26662 :
    Part jitter 50 26662 (71941278203, 75866625379) (72491125341, 76454508726) := ⟨by decide +kernel⟩

private theorem segJitter26712 :
    Part jitter 50 26712 (72491125341, 76454508726) (73045500253, 77045073023) := ⟨by decide +kernel⟩

private theorem segJitter26762 :
    Part jitter 50 26762 (73045500253, 77045073023) (73603764449, 77637491950) := ⟨by decide +kernel⟩

private theorem segJitter26812 :
    Part jitter 50 26812 (73603764449, 77637491950) (74165261581, 78230927739) := ⟨by decide +kernel⟩

private theorem segJitter26862 :
    Part jitter 50 26862 (74165261581, 78230927739) (74729320641, 78824535653) := ⟨by decide +kernel⟩

private theorem segJitter26912 :
    Part jitter 50 26912 (74729320641, 78824535653) (75295259289, 79417468625) := ⟨by decide +kernel⟩

private theorem segJitter26962 :
    Part jitter 50 26962 (75295259289, 79417468625) (75862387317, 80008881921) := ⟨by decide +kernel⟩

private theorem segJitter27012 :
    Part jitter 50 27012 (75862387317, 80008881921) (76430010151, 80597937775) := ⟨by decide +kernel⟩

private theorem segJitter27062 :
    Part jitter 50 27062 (76430010151, 80597937775) (76997432393, 81183810017) := ⟨by decide +kernel⟩

private theorem segJitter27112 :
    Part jitter 50 27112 (76997432393, 81183810017) (77563961368, 81765688487) := ⟨by decide +kernel⟩

private theorem segJitter27162 :
    Part jitter 50 27162 (77563961368, 81765688487) (78128910626, 82342783376) := ⟨by decide +kernel⟩

private theorem segJitter27212 :
    Part jitter 50 27212 (78128910626, 82342783376) (78691603327, 82914329322) := ⟨by decide +kernel⟩

private theorem segJitter27262 :
    Part jitter 50 27262 (78691603327, 82914329322) (79251375540, 83479589226) := ⟨by decide +kernel⟩

private theorem segJitter27312 :
    Part jitter 50 27312 (79251375540, 83479589226) (79807579393, 84037857766) := ⟨by decide +kernel⟩

private theorem segJitter27362 :
    Part jitter 50 27362 (79807579393, 84037857766) (80359586006, 84588464638) := ⟨by decide +kernel⟩

private theorem segJitter27412 :
    Part jitter 50 27412 (80359586006, 84588464638) (80906788238, 85130777344) := ⟨by decide +kernel⟩

private theorem segJitter27462 :
    Part jitter 50 27462 (80906788238, 85130777344) (81448603209, 85664203683) := ⟨by decide +kernel⟩

theorem blockJitter25912 :
    Part jitter 1600 25912 (64587877447, 67853125609) (81448603209, 85664203683) :=
  (chain (chain (chain (chain (chain segJitter25912 segJitter25962) (chain segJitter26012 segJitter26062)) (chain (chain segJitter26112 segJitter26162) (chain segJitter26212 segJitter26262))) (chain (chain (chain segJitter26312 segJitter26362) (chain segJitter26412 segJitter26462)) (chain (chain segJitter26512 segJitter26562) (chain segJitter26612 segJitter26662)))) (chain (chain (chain (chain segJitter26712 segJitter26762) (chain segJitter26812 segJitter26862)) (chain (chain segJitter26912 segJitter26962) (chain segJitter27012 segJitter27062))) (chain (chain (chain segJitter27112 segJitter27162) (chain segJitter27212 segJitter27262)) (chain (chain segJitter27312 segJitter27362) (chain segJitter27412 segJitter27462)))))

#print axioms blockJitter25912
end Latch
