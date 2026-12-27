import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter19512 :
    Part jitter 50 19512 (47102524732, 49183371294) (47125566932, 49208296867) := ⟨by decide +kernel⟩

private theorem segJitter19562 :
    Part jitter 50 19562 (47125566932, 49208296867) (47149176026, 49233758180) := ⟨by decide +kernel⟩

private theorem segJitter19612 :
    Part jitter 50 19612 (47149176026, 49233758180) (47173364082, 49259768512) := ⟨by decide +kernel⟩

private theorem segJitter19662 :
    Part jitter 50 19662 (47173364082, 49259768512) (47198143449, 49286341440) := ⟨by decide +kernel⟩

private theorem segJitter19712 :
    Part jitter 50 19712 (47198143449, 49286341440) (47223526784, 49313490825) := ⟨by decide +kernel⟩

private theorem segJitter19762 :
    Part jitter 50 19762 (47223526784, 49313490825) (47249527042, 49341230848) := ⟨by decide +kernel⟩

private theorem segJitter19812 :
    Part jitter 50 19812 (47249527042, 49341230848) (47276157493, 49369575989) := ⟨by decide +kernel⟩

private theorem segJitter19862 :
    Part jitter 50 19862 (47276157493, 49369575989) (47303431722, 49398541055) := ⟨by decide +kernel⟩

private theorem segJitter19912 :
    Part jitter 50 19912 (47303431722, 49398541055) (47331363642, 49428141179) := ⟨by decide +kernel⟩

private theorem segJitter19962 :
    Part jitter 50 19962 (47331363642, 49428141179) (47359967498, 49458391833) := ⟨by decide +kernel⟩

private theorem segJitter20012 :
    Part jitter 50 20012 (47359967498, 49458391833) (47389257865, 49489308825) := ⟨by decide +kernel⟩

private theorem segJitter20062 :
    Part jitter 50 20062 (47389257865, 49489308825) (47419249676, 49520908321) := ⟨by decide +kernel⟩

private theorem segJitter20112 :
    Part jitter 50 20112 (47419249676, 49520908321) (47449958208, 49553206844) := ⟨by decide +kernel⟩

private theorem segJitter20162 :
    Part jitter 50 20162 (47449958208, 49553206844) (47481399104, 49586221290) := ⟨by decide +kernel⟩

private theorem segJitter20212 :
    Part jitter 50 20212 (47481399104, 49586221290) (47513588368, 49619968941) := ⟨by decide +kernel⟩

private theorem segJitter20262 :
    Part jitter 50 20262 (47513588368, 49619968941) (47546542389, 49654467459) := ⟨by decide +kernel⟩

private theorem segJitter20312 :
    Part jitter 50 20312 (47546542389, 49654467459) (47580277930, 49689734911) := ⟨by decide +kernel⟩

private theorem segJitter20362 :
    Part jitter 50 20362 (47580277930, 49689734911) (47614812153, 49725789765) := ⟨by decide +kernel⟩

private theorem segJitter20412 :
    Part jitter 50 20412 (47614812153, 49725789765) (47650162613, 49762650912) := ⟨by decide +kernel⟩

private theorem segJitter20462 :
    Part jitter 50 20462 (47650162613, 49762650912) (47686347277, 49800337671) := ⟨by decide +kernel⟩

private theorem segJitter20512 :
    Part jitter 50 20512 (47686347277, 49800337671) (47723384533, 49838869797) := ⟨by decide +kernel⟩

private theorem segJitter20562 :
    Part jitter 50 20562 (47723384533, 49838869797) (47761293189, 49878267504) := ⟨by decide +kernel⟩

private theorem segJitter20612 :
    Part jitter 50 20612 (47761293189, 49878267504) (47800092493, 49918551457) := ⟨by decide +kernel⟩

private theorem segJitter20662 :
    Part jitter 50 20662 (47800092493, 49918551457) (47839802127, 49959742795) := ⟨by decide +kernel⟩

private theorem segJitter20712 :
    Part jitter 50 20712 (47839802127, 49959742795) (47880442237, 50001863147) := ⟨by decide +kernel⟩

private theorem segJitter20762 :
    Part jitter 50 20762 (47880442237, 50001863147) (47922033430, 50044934630) := ⟨by decide +kernel⟩

private theorem segJitter20812 :
    Part jitter 50 20812 (47922033430, 50044934630) (47964596795, 50088979877) := ⟨by decide +kernel⟩

private theorem segJitter20862 :
    Part jitter 50 20862 (47964596795, 50088979877) (48008153879, 50134022033) := ⟨by decide +kernel⟩

private theorem segJitter20912 :
    Part jitter 50 20912 (48008153879, 50134022033) (48052726741, 50180084778) := ⟨by decide +kernel⟩

private theorem segJitter20962 :
    Part jitter 50 20962 (48052726741, 50180084778) (48098337942, 50227192344) := ⟨by decide +kernel⟩

private theorem segJitter21012 :
    Part jitter 50 21012 (48098337942, 50227192344) (48145010556, 50275369514) := ⟨by decide +kernel⟩

private theorem segJitter21062 :
    Part jitter 50 21062 (48145010556, 50275369514) (48192768183, 50324641650) := ⟨by decide +kernel⟩

theorem blockJitter19512 :
    Part jitter 1600 19512 (47102524732, 49183371294) (48192768183, 50324641650) :=
  (chain (chain (chain (chain (chain segJitter19512 segJitter19562) (chain segJitter19612 segJitter19662)) (chain (chain segJitter19712 segJitter19762) (chain segJitter19812 segJitter19862))) (chain (chain (chain segJitter19912 segJitter19962) (chain segJitter20012 segJitter20062)) (chain (chain segJitter20112 segJitter20162) (chain segJitter20212 segJitter20262)))) (chain (chain (chain (chain segJitter20312 segJitter20362) (chain segJitter20412 segJitter20462)) (chain (chain segJitter20512 segJitter20562) (chain segJitter20612 segJitter20662))) (chain (chain (chain segJitter20712 segJitter20762) (chain segJitter20812 segJitter20862)) (chain (chain segJitter20912 segJitter20962) (chain segJitter21012 segJitter21062)))))

#print axioms blockJitter19512
end Latch
