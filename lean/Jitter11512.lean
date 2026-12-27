import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter11512 :
    Part jitter 50 11512 (47514898933, 46739617111) (47482380604, 46773391068) := ⟨by decide +kernel⟩

private theorem segJitter11562 :
    Part jitter 50 11562 (47482380604, 46773391068) (47450632042, 46806424484) := ⟨by decide +kernel⟩

private theorem segJitter11612 :
    Part jitter 50 11612 (47450632042, 46806424484) (47419636150, 46838735118) := ⟨by decide +kernel⟩

private theorem segJitter11662 :
    Part jitter 50 11662 (47419636150, 46838735118) (47389376248, 46870340325) := ⟨by decide +kernel⟩

private theorem segJitter11712 :
    Part jitter 50 11712 (47389376248, 46870340325) (47359836071, 46901257075) := ⟨by decide +kernel⟩

private theorem segJitter11762 :
    Part jitter 50 11762 (47359836071, 46901257075) (47330999754, 46931501939) := ⟨by decide +kernel⟩

private theorem segJitter11812 :
    Part jitter 50 11812 (47330999754, 46931501939) (47302851818, 46961091125) := ⟨by decide +kernel⟩

private theorem segJitter11862 :
    Part jitter 50 11862 (47302851818, 46961091125) (47275377175, 46990040466) := ⟨by decide +kernel⟩

private theorem segJitter11912 :
    Part jitter 50 11912 (47275377175, 46990040466) (47248561096, 47018365451) := ⟨by decide +kernel⟩

private theorem segJitter11962 :
    Part jitter 50 11962 (47248561096, 47018365451) (47222389224, 47046081217) := ⟨by decide +kernel⟩

private theorem segJitter12012 :
    Part jitter 50 12012 (47222389224, 47046081217) (47196847556, 47073202567) := ⟨by decide +kernel⟩

private theorem segJitter12062 :
    Part jitter 50 12062 (47196847556, 47073202567) (47171922437, 47099743971) := ⟨by decide +kernel⟩

private theorem segJitter12112 :
    Part jitter 50 12112 (47171922437, 47099743971) (47147600549, 47125719579) := ⟨by decide +kernel⟩

private theorem segJitter12162 :
    Part jitter 50 12162 (47147600549, 47125719579) (47123868907, 47151143232) := ⟨by decide +kernel⟩

private theorem segJitter12212 :
    Part jitter 50 12212 (47123868907, 47151143232) (47100714854, 47176028471) := ⟨by decide +kernel⟩

private theorem segJitter12262 :
    Part jitter 50 12262 (47100714854, 47176028471) (47078126035, 47200388530) := ⟨by decide +kernel⟩

private theorem segJitter12312 :
    Part jitter 50 12312 (47078126035, 47200388530) (47056090422, 47224236364) := ⟨by decide +kernel⟩

private theorem segJitter12362 :
    Part jitter 50 12362 (47056090422, 47224236364) (47034596279, 47247584642) := ⟨by decide +kernel⟩

private theorem segJitter12412 :
    Part jitter 50 12412 (47034596279, 47247584642) (47013632166, 47270445759) := ⟨by decide +kernel⟩

private theorem segJitter12462 :
    Part jitter 50 12462 (47013632166, 47270445759) (46993186933, 47292831847) := ⟨by decide +kernel⟩

private theorem segJitter12512 :
    Part jitter 50 12512 (46993186933, 47292831847) (46973249712, 47314754777) := ⟨by decide +kernel⟩

private theorem segJitter12562 :
    Part jitter 50 12562 (46973249712, 47314754777) (46953809910, 47336226166) := ⟨by decide +kernel⟩

private theorem segJitter12612 :
    Part jitter 50 12612 (46953809910, 47336226166) (46934857207, 47357257391) := ⟨by decide +kernel⟩

private theorem segJitter12662 :
    Part jitter 50 12662 (46934857207, 47357257391) (46916381544, 47377859576) := ⟨by decide +kernel⟩

private theorem segJitter12712 :
    Part jitter 50 12712 (46916381544, 47377859576) (46898373123, 47398043626) := ⟨by decide +kernel⟩

private theorem segJitter12762 :
    Part jitter 50 12762 (46898373123, 47398043626) (46880822396, 47417820202) := ⟨by decide +kernel⟩

private theorem segJitter12812 :
    Part jitter 50 12812 (46880822396, 47417820202) (46863720063, 47437199766) := ⟨by decide +kernel⟩

private theorem segJitter12862 :
    Part jitter 50 12862 (46863720063, 47437199766) (46847057070, 47456192545) := ⟨by decide +kernel⟩

private theorem segJitter12912 :
    Part jitter 50 12912 (46847057070, 47456192545) (46830824597, 47474808565) := ⟨by decide +kernel⟩

private theorem segJitter12962 :
    Part jitter 50 12962 (46830824597, 47474808565) (46815014048, 47493057646) := ⟨by decide +kernel⟩

private theorem segJitter13012 :
    Part jitter 50 13012 (46815014048, 47493057646) (46799617063, 47510949412) := ⟨by decide +kernel⟩

private theorem segJitter13062 :
    Part jitter 50 13062 (46799617063, 47510949412) (46784625505, 47528493296) := ⟨by decide +kernel⟩

theorem blockJitter11512 :
    Part jitter 1600 11512 (47514898933, 46739617111) (46784625505, 47528493296) :=
  (chain (chain (chain (chain (chain segJitter11512 segJitter11562) (chain segJitter11612 segJitter11662)) (chain (chain segJitter11712 segJitter11762) (chain segJitter11812 segJitter11862))) (chain (chain (chain segJitter11912 segJitter11962) (chain segJitter12012 segJitter12062)) (chain (chain segJitter12112 segJitter12162) (chain segJitter12212 segJitter12262)))) (chain (chain (chain (chain segJitter12312 segJitter12362) (chain segJitter12412 segJitter12462)) (chain (chain segJitter12512 segJitter12562) (chain segJitter12612 segJitter12662))) (chain (chain (chain segJitter12712 segJitter12762) (chain segJitter12812 segJitter12862)) (chain (chain segJitter12912 segJitter12962) (chain segJitter13012 segJitter13062)))))

#print axioms blockJitter11512
end Latch
