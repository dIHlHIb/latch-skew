import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter6712 :
    Part jitter 50 6712 (16634604540, 54782240974) (17568545998, 54109816631) := ⟨by decide +kernel⟩

private theorem segJitter6762 :
    Part jitter 50 6762 (17568545998, 54109816631) (18499025799, 53464906035) := ⟨by decide +kernel⟩

private theorem segJitter6812 :
    Part jitter 50 6812 (18499025799, 53464906035) (19415887580, 52846591441) := ⟨by decide +kernel⟩

private theorem segJitter6862 :
    Part jitter 50 6862 (19415887580, 52846591441) (20319612963, 52253939673) := ⟨by decide +kernel⟩

private theorem segJitter6912 :
    Part jitter 50 6912 (20319612963, 52253939673) (21210673903, 51686054553) := ⟨by decide +kernel⟩

private theorem segJitter6962 :
    Part jitter 50 6962 (21210673903, 51686054553) (22089532625, 51142075196) := ⟨by decide +kernel⟩

private theorem segJitter7012 :
    Part jitter 50 7012 (22089532625, 51142075196) (22956641526, 50621174345) := ⟨by decide +kernel⟩

private theorem segJitter7062 :
    Part jitter 50 7062 (22956641526, 50621174345) (23812443166, 50122556788) := ⟨by decide +kernel⟩

private theorem segJitter7112 :
    Part jitter 50 7112 (23812443166, 50122556788) (24657370268, 49645457822) := ⟨by decide +kernel⟩

private theorem segJitter7162 :
    Part jitter 50 7162 (24657370268, 49645457822) (25491845704, 49189141798) := ⟨by decide +kernel⟩

private theorem segJitter7212 :
    Part jitter 50 7212 (25491845704, 49189141798) (26316282549, 48752900707) := ⟨by decide +kernel⟩

private theorem segJitter7262 :
    Part jitter 50 7262 (26316282549, 48752900707) (27131084110, 48336052824) := ⟨by decide +kernel⟩

private theorem segJitter7312 :
    Part jitter 50 7312 (27131084110, 48336052824) (27936644025, 47937941412) := ⟨by decide +kernel⟩

private theorem segJitter7362 :
    Part jitter 50 7362 (27936644025, 47937941412) (28733346294, 47557933492) := ⟨by decide +kernel⟩

private theorem segJitter7412 :
    Part jitter 50 7412 (28733346294, 47557933492) (29521565388, 47195418636) := ⟨by decide +kernel⟩

private theorem segJitter7462 :
    Part jitter 50 7462 (29521565388, 47195418636) (30301666334, 46849807819) := ⟨by decide +kernel⟩

private theorem segJitter7512 :
    Part jitter 50 7512 (30301666334, 46849807819) (31074004806, 46520532340) := ⟨by decide +kernel⟩

private theorem segJitter7562 :
    Part jitter 50 7562 (31074004806, 46520532340) (31838927227, 46207042753) := ⟨by decide +kernel⟩

private theorem segJitter7612 :
    Part jitter 50 7612 (31838927227, 46207042753) (32596770894, 45908810244) := ⟨by decide +kernel⟩

private theorem segJitter7662 :
    Part jitter 50 7662 (32596770894, 45908810244) (33347865504, 45625498047) := ⟨by decide +kernel⟩

private theorem segJitter7712 :
    Part jitter 50 7712 (33347865504, 45625498047) (34092539937, 45357070987) := ⟨by decide +kernel⟩

private theorem segJitter7762 :
    Part jitter 50 7762 (34092539937, 45357070987) (34831125544, 45103525363) := ⟨by decide +kernel⟩

private theorem segJitter7812 :
    Part jitter 50 7812 (34831125544, 45103525363) (35563956170, 44864861172) := ⟨by decide +kernel⟩

private theorem segJitter7862 :
    Part jitter 50 7862 (35563956170, 44864861172) (36291368111, 44641082410) := ⟨by decide +kernel⟩

private theorem segJitter7912 :
    Part jitter 50 7912 (36291368111, 44641082410) (37013700066, 44432197354) := ⟨by decide +kernel⟩

private theorem segJitter7962 :
    Part jitter 50 7962 (37013700066, 44432197354) (37731293105, 44238218845) := ⟨by decide +kernel⟩

private theorem segJitter8012 :
    Part jitter 50 8012 (37731293105, 44238218845) (38444490612, 44059164568) := ⟨by decide +kernel⟩

private theorem segJitter8062 :
    Part jitter 50 8062 (38444490612, 44059164568) (39153638284, 43895057332) := ⟨by decide +kernel⟩

private theorem segJitter8112 :
    Part jitter 50 8112 (39153638284, 43895057332) (39859084101, 43745925340) := ⟨by decide +kernel⟩

private theorem segJitter8162 :
    Part jitter 50 8162 (39859084101, 43745925340) (40561178313, 43611802462) := ⟨by decide +kernel⟩

private theorem segJitter8212 :
    Part jitter 50 8212 (40561178313, 43611802462) (41260273442, 43492728531) := ⟨by decide +kernel⟩

private theorem segJitter8262 :
    Part jitter 50 8262 (41260273442, 43492728531) (41956724275, 43388749577) := ⟨by decide +kernel⟩

theorem blockJitter6712 :
    Part jitter 1600 6712 (16634604540, 54782240974) (41956724275, 43388749577) :=
  (chain (chain (chain (chain (chain segJitter6712 segJitter6762) (chain segJitter6812 segJitter6862)) (chain (chain segJitter6912 segJitter6962) (chain segJitter7012 segJitter7062))) (chain (chain (chain segJitter7112 segJitter7162) (chain segJitter7212 segJitter7262)) (chain (chain segJitter7312 segJitter7362) (chain segJitter7412 segJitter7462)))) (chain (chain (chain (chain segJitter7512 segJitter7562) (chain segJitter7612 segJitter7662)) (chain (chain segJitter7712 segJitter7762) (chain segJitter7812 segJitter7862))) (chain (chain (chain segJitter7912 segJitter7962) (chain segJitter8012 segJitter8062)) (chain (chain segJitter8112 segJitter8162) (chain segJitter8212 segJitter8262)))))

#print axioms blockJitter6712
end Latch
