import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter21112 :
    Part jitter 50 21112 (48192768183, 50324641650) (48241634952, 50375034701) := ⟨by decide +kernel⟩

private theorem segJitter21162 :
    Part jitter 50 21162 (48241634952, 50375034701) (48291635548, 50426575210) := ⟨by decide +kernel⟩

private theorem segJitter21212 :
    Part jitter 50 21212 (48291635548, 50426575210) (48342795211, 50479290345) := ⟨by decide +kernel⟩

private theorem segJitter21262 :
    Part jitter 50 21262 (48342795211, 50479290345) (48395139759, 50533207904) := ⟨by decide +kernel⟩

private theorem segJitter21312 :
    Part jitter 50 21312 (48395139759, 50533207904) (48448695584, 50588356327) := ⟨by decide +kernel⟩

private theorem segJitter21362 :
    Part jitter 50 21362 (48448695584, 50588356327) (48503489667, 50644764719) := ⟨by decide +kernel⟩

private theorem segJitter21412 :
    Part jitter 50 21412 (48503489667, 50644764719) (48559549618, 50702462868) := ⟨by decide +kernel⟩

private theorem segJitter21462 :
    Part jitter 50 21462 (48559549618, 50702462868) (48616903649, 50761481251) := ⟨by decide +kernel⟩

private theorem segJitter21512 :
    Part jitter 50 21512 (48616903649, 50761481251) (48675580615, 50821851059) := ⟨by decide +kernel⟩

private theorem segJitter21562 :
    Part jitter 50 21562 (48675580615, 50821851059) (48735610011, 50883604215) := ⟨by decide +kernel⟩

private theorem segJitter21612 :
    Part jitter 50 21612 (48735610011, 50883604215) (48797021992, 50946773391) := ⟨by decide +kernel⟩

private theorem segJitter21662 :
    Part jitter 50 21662 (48797021992, 50946773391) (48859847398, 51011392020) := ⟨by decide +kernel⟩

private theorem segJitter21712 :
    Part jitter 50 21712 (48859847398, 51011392020) (48924117737, 51077494326) := ⟨by decide +kernel⟩

private theorem segJitter21762 :
    Part jitter 50 21762 (48924117737, 51077494326) (48989865229, 51145115336) := ⟨by decide +kernel⟩

private theorem segJitter21812 :
    Part jitter 50 21812 (48989865229, 51145115336) (49057122819, 51214290896) := ⟨by decide +kernel⟩

private theorem segJitter21862 :
    Part jitter 50 21862 (49057122819, 51214290896) (49125924170, 51285057703) := ⟨by decide +kernel⟩

private theorem segJitter21912 :
    Part jitter 50 21912 (49125924170, 51285057703) (49196303695, 51357453311) := ⟨by decide +kernel⟩

private theorem segJitter21962 :
    Part jitter 50 21962 (49196303695, 51357453311) (49268296570, 51431516167) := ⟨by decide +kernel⟩

private theorem segJitter22012 :
    Part jitter 50 22012 (49268296570, 51431516167) (49341938750, 51507285626) := ⟨by decide +kernel⟩

private theorem segJitter22062 :
    Part jitter 50 22062 (49341938750, 51507285626) (49417266975, 51584801976) := ⟨by decide +kernel⟩

private theorem segJitter22112 :
    Part jitter 50 22112 (49417266975, 51584801976) (49494318800, 51664106448) := ⟨by decide +kernel⟩

private theorem segJitter22162 :
    Part jitter 50 22162 (49494318800, 51664106448) (49573132609, 51745241263) := ⟨by decide +kernel⟩

private theorem segJitter22212 :
    Part jitter 50 22212 (49573132609, 51745241263) (49653747616, 51828249637) := ⟨by decide +kernel⟩

private theorem segJitter22262 :
    Part jitter 50 22262 (49653747616, 51828249637) (49736203901, 51913175814) := ⟨by decide +kernel⟩

private theorem segJitter22312 :
    Part jitter 50 22312 (49736203901, 51913175814) (49820542423, 52000065087) := ⟨by decide +kernel⟩

private theorem segJitter22362 :
    Part jitter 50 22362 (49820542423, 52000065087) (49906805027, 52088963825) := ⟨by decide +kernel⟩

private theorem segJitter22412 :
    Part jitter 50 22412 (49906805027, 52088963825) (49995034477, 52179919505) := ⟨by decide +kernel⟩

private theorem segJitter22462 :
    Part jitter 50 22462 (49995034477, 52179919505) (50085274463, 52272980739) := ⟨by decide +kernel⟩

private theorem segJitter22512 :
    Part jitter 50 22512 (50085274463, 52272980739) (50177569623, 52368197296) := ⟨by decide +kernel⟩

private theorem segJitter22562 :
    Part jitter 50 22562 (50177569623, 52368197296) (50271965558, 52465620127) := ⟨by decide +kernel⟩

private theorem segJitter22612 :
    Part jitter 50 22612 (50271965558, 52465620127) (50368508855, 52565301411) := ⟨by decide +kernel⟩

private theorem segJitter22662 :
    Part jitter 50 22662 (50368508855, 52565301411) (50467247112, 52667294570) := ⟨by decide +kernel⟩

theorem blockJitter21112 :
    Part jitter 1600 21112 (48192768183, 50324641650) (50467247112, 52667294570) :=
  (chain (chain (chain (chain (chain segJitter21112 segJitter21162) (chain segJitter21212 segJitter21262)) (chain (chain segJitter21312 segJitter21362) (chain segJitter21412 segJitter21462))) (chain (chain (chain segJitter21512 segJitter21562) (chain segJitter21612 segJitter21662)) (chain (chain segJitter21712 segJitter21762) (chain segJitter21812 segJitter21862)))) (chain (chain (chain (chain segJitter21912 segJitter21962) (chain segJitter22012 segJitter22062)) (chain (chain segJitter22112 segJitter22162) (chain segJitter22212 segJitter22262))) (chain (chain (chain segJitter22312 segJitter22362) (chain segJitter22412 segJitter22462)) (chain (chain segJitter22512 segJitter22562) (chain segJitter22612 segJitter22662)))))

#print axioms blockJitter21112
end Latch
