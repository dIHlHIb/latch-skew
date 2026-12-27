import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter16312 :
    Part jitter 50 16312 (46430302206, 48256165399) (46432205624, 48265462514) := ⟨by decide +kernel⟩

private theorem segJitter16362 :
    Part jitter 50 16362 (46432205624, 48265462514) (46434320722, 48274805437) := ⟨by decide +kernel⟩

private theorem segJitter16412 :
    Part jitter 50 16412 (46434320722, 48274805437) (46436648565, 48284199009) := ⟨by decide +kernel⟩

private theorem segJitter16462 :
    Part jitter 50 16462 (46436648565, 48284199009) (46439190340, 48293648103) := ⟨by decide +kernel⟩

private theorem segJitter16512 :
    Part jitter 50 16512 (46439190340, 48293648103) (46441947343, 48303157615) := ⟨by decide +kernel⟩

private theorem segJitter16562 :
    Part jitter 50 16562 (46441947343, 48303157615) (46444920985, 48312732477) := ⟨by decide +kernel⟩

private theorem segJitter16612 :
    Part jitter 50 16612 (46444920985, 48312732477) (46448112782, 48322377651) := ⟨by decide +kernel⟩

private theorem segJitter16662 :
    Part jitter 50 16662 (46448112782, 48322377651) (46451524367, 48332098135) := ⟨by decide +kernel⟩

private theorem segJitter16712 :
    Part jitter 50 16712 (46451524367, 48332098135) (46455157482, 48341898972) := ⟨by decide +kernel⟩

private theorem segJitter16762 :
    Part jitter 50 16762 (46455157482, 48341898972) (46459013991, 48351785234) := ⟨by decide +kernel⟩

private theorem segJitter16812 :
    Part jitter 50 16812 (46459013991, 48351785234) (46463095862, 48361762054) := ⟨by decide +kernel⟩

private theorem segJitter16862 :
    Part jitter 50 16862 (46463095862, 48361762054) (46467405188, 48371834603) := ⟨by decide +kernel⟩

private theorem segJitter16912 :
    Part jitter 50 16912 (46467405188, 48371834603) (46471944177, 48382008100) := ⟨by decide +kernel⟩

private theorem segJitter16962 :
    Part jitter 50 16962 (46471944177, 48382008100) (46476715161, 48392287821) := ⟨by decide +kernel⟩

private theorem segJitter17012 :
    Part jitter 50 17012 (46476715161, 48392287821) (46481720580, 48402679089) := ⟨by decide +kernel⟩

private theorem segJitter17062 :
    Part jitter 50 17062 (46481720580, 48402679089) (46486963001, 48413187295) := ⟨by decide +kernel⟩

private theorem segJitter17112 :
    Part jitter 50 17112 (46486963001, 48413187295) (46492445117, 48423817888) := ⟨by decide +kernel⟩

private theorem segJitter17162 :
    Part jitter 50 17162 (46492445117, 48423817888) (46498169735, 48434576377) := ⟨by decide +kernel⟩

private theorem segJitter17212 :
    Part jitter 50 17212 (46498169735, 48434576377) (46504139794, 48445468343) := ⟨by decide +kernel⟩

private theorem segJitter17262 :
    Part jitter 50 17262 (46504139794, 48445468343) (46510358361, 48456499426) := ⟨by decide +kernel⟩

private theorem segJitter17312 :
    Part jitter 50 17312 (46510358361, 48456499426) (46516828619, 48467675351) := ⟨by decide +kernel⟩

private theorem segJitter17362 :
    Part jitter 50 17362 (46516828619, 48467675351) (46523553892, 48479001914) := ⟨by decide +kernel⟩

private theorem segJitter17412 :
    Part jitter 50 17412 (46523553892, 48479001914) (46530537636, 48490484986) := ⟨by decide +kernel⟩

private theorem segJitter17462 :
    Part jitter 50 17462 (46530537636, 48490484986) (46537783432, 48502130522) := ⟨by decide +kernel⟩

private theorem segJitter17512 :
    Part jitter 50 17512 (46537783432, 48502130522) (46545295001, 48513944564) := ⟨by decide +kernel⟩

private theorem segJitter17562 :
    Part jitter 50 17562 (46545295001, 48513944564) (46553076193, 48525933234) := ⟨by decide +kernel⟩

private theorem segJitter17612 :
    Part jitter 50 17612 (46553076193, 48525933234) (46561131005, 48538102755) := ⟨by decide +kernel⟩

private theorem segJitter17662 :
    Part jitter 50 17662 (46561131005, 48538102755) (46569463577, 48550459436) := ⟨by decide +kernel⟩

private theorem segJitter17712 :
    Part jitter 50 17712 (46569463577, 48550459436) (46578078180, 48563009690) := ⟨by decide +kernel⟩

private theorem segJitter17762 :
    Part jitter 50 17762 (46578078180, 48563009690) (46586979243, 48575760026) := ⟨by decide +kernel⟩

private theorem segJitter17812 :
    Part jitter 50 17812 (46586979243, 48575760026) (46596171328, 48588717060) := ⟨by decide +kernel⟩

private theorem segJitter17862 :
    Part jitter 50 17862 (46596171328, 48588717060) (46605659154, 48601887516) := ⟨by decide +kernel⟩

theorem blockJitter16312 :
    Part jitter 1600 16312 (46430302206, 48256165399) (46605659154, 48601887516) :=
  (chain (chain (chain (chain (chain segJitter16312 segJitter16362) (chain segJitter16412 segJitter16462)) (chain (chain segJitter16512 segJitter16562) (chain segJitter16612 segJitter16662))) (chain (chain (chain segJitter16712 segJitter16762) (chain segJitter16812 segJitter16862)) (chain (chain segJitter16912 segJitter16962) (chain segJitter17012 segJitter17062)))) (chain (chain (chain (chain segJitter17112 segJitter17162) (chain segJitter17212 segJitter17262)) (chain (chain segJitter17312 segJitter17362) (chain segJitter17412 segJitter17462))) (chain (chain (chain segJitter17512 segJitter17562) (chain segJitter17612 segJitter17662)) (chain (chain segJitter17712 segJitter17762) (chain segJitter17812 segJitter17862)))))

#print axioms blockJitter16312
end Latch
