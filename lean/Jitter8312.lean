import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter8312 :
    Part jitter 50 8312 (41956724275, 43388749577) (42650887877, 43299918115) := ⟨by decide +kernel⟩

private theorem segJitter8362 :
    Part jitter 50 8362 (42650887877, 43299918115) (43343123602, 43226293429) := ⟨by decide +kernel⟩

private theorem segJitter8412 :
    Part jitter 50 8412 (43343123602, 43226293429) (44033793102, 43167941826) := ⟨by decide +kernel⟩

private theorem segJitter8462 :
    Part jitter 50 8462 (44033793102, 43167941826) (44723260361, 43124936921) := ⟨by decide +kernel⟩

private theorem segJitter8512 :
    Part jitter 50 8512 (44723260361, 43124936921) (45411891718, 43097359900) := ⟨by decide +kernel⟩

private theorem segJitter8562 :
    Part jitter 50 8562 (45411891718, 43097359900) (46100055893, 43085299794) := ⟨by decide +kernel⟩

private theorem segJitter8612 :
    Part jitter 50 8612 (46100055893, 43085299794) (46788121590, 43088853715) := ⟨by decide +kernel⟩

private theorem segJitter8662 :
    Part jitter 50 8662 (46788121590, 43088853715) (47476455839, 43108127106) := ⟨by decide +kernel⟩

private theorem segJitter8712 :
    Part jitter 50 8712 (47476455839, 43108127106) (48165434329, 43143234017) := ⟨by decide +kernel⟩

private theorem segJitter8762 :
    Part jitter 50 8762 (48165434329, 43143234017) (48855435626, 43194297439) := ⟨by decide +kernel⟩

private theorem segJitter8812 :
    Part jitter 50 8812 (48855435626, 43194297439) (49546840908, 43261449626) := ⟨by decide +kernel⟩

private theorem segJitter8862 :
    Part jitter 50 8862 (49546840908, 43261449626) (50240033987, 43344832369) := ⟨by decide +kernel⟩

private theorem segJitter8912 :
    Part jitter 50 8912 (50240033987, 43344832369) (50774072773, 43444242298) := ⟨by decide +kernel⟩

private theorem segJitter8962 :
    Part jitter 50 8962 (50774072773, 43444242298) (50665293112, 43552657949) := ⟨by decide +kernel⟩

private theorem segJitter9012 :
    Part jitter 50 9012 (50665293112, 43552657949) (50559074213, 43659256796) := ⟨by decide +kernel⟩

private theorem segJitter9062 :
    Part jitter 50 9062 (50559074213, 43659256796) (50455354970, 43763365927) := ⟨by decide +kernel⟩

private theorem segJitter9112 :
    Part jitter 50 9112 (50455354970, 43763365927) (50354074682, 43865046239) := ⟨by decide +kernel⟩

private theorem segJitter9162 :
    Part jitter 50 9162 (50354074682, 43865046239) (50255174248, 43964357043) := ⟨by decide +kernel⟩

private theorem segJitter9212 :
    Part jitter 50 9212 (50255174248, 43964357043) (50158596107, 44061356106) := ⟨by decide +kernel⟩

private theorem segJitter9262 :
    Part jitter 50 9262 (50158596107, 44061356106) (50064284193, 44156099712) := ⟨by decide +kernel⟩

private theorem segJitter9312 :
    Part jitter 50 9312 (50064284193, 44156099712) (49972183896, 44248642686) := ⟨by decide +kernel⟩

private theorem segJitter9362 :
    Part jitter 50 9362 (49972183896, 44248642686) (49882242015, 44339038450) := ⟨by decide +kernel⟩

private theorem segJitter9412 :
    Part jitter 50 9412 (49882242015, 44339038450) (49794406736, 44427339062) := ⟨by decide +kernel⟩

private theorem segJitter9462 :
    Part jitter 50 9462 (49794406736, 44427339062) (49708627572, 44513595242) := ⟨by decide +kernel⟩

private theorem segJitter9512 :
    Part jitter 50 9512 (49708627572, 44513595242) (49624855325, 44597856431) := ⟨by decide +kernel⟩

private theorem segJitter9562 :
    Part jitter 50 9562 (49624855325, 44597856431) (49543042076, 44680170806) := ⟨by decide +kernel⟩

private theorem segJitter9612 :
    Part jitter 50 9612 (49543042076, 44680170806) (49463141116, 44760585333) := ⟨by decide +kernel⟩

private theorem segJitter9662 :
    Part jitter 50 9662 (49463141116, 44760585333) (49385106927, 44839145778) := ⟨by decide +kernel⟩

private theorem segJitter9712 :
    Part jitter 50 9712 (49385106927, 44839145778) (49308895159, 44915896773) := ⟨by decide +kernel⟩

private theorem segJitter9762 :
    Part jitter 50 9762 (49308895159, 44915896773) (49234462580, 44990881825) := ⟨by decide +kernel⟩

private theorem segJitter9812 :
    Part jitter 50 9812 (49234462580, 44990881825) (49161767061, 45064143346) := ⟨by decide +kernel⟩

private theorem segJitter9862 :
    Part jitter 50 9862 (49161767061, 45064143346) (49090767535, 45135722698) := ⟨by decide +kernel⟩

theorem blockJitter8312 :
    Part jitter 1600 8312 (41956724275, 43388749577) (49090767535, 45135722698) :=
  (chain (chain (chain (chain (chain segJitter8312 segJitter8362) (chain segJitter8412 segJitter8462)) (chain (chain segJitter8512 segJitter8562) (chain segJitter8612 segJitter8662))) (chain (chain (chain segJitter8712 segJitter8762) (chain segJitter8812 segJitter8862)) (chain (chain segJitter8912 segJitter8962) (chain segJitter9012 segJitter9062)))) (chain (chain (chain (chain segJitter9112 segJitter9162) (chain segJitter9212 segJitter9262)) (chain (chain segJitter9312 segJitter9362) (chain segJitter9412 segJitter9462))) (chain (chain (chain segJitter9512 segJitter9562) (chain segJitter9612 segJitter9662)) (chain (chain segJitter9712 segJitter9762) (chain segJitter9812 segJitter9862)))))

#print axioms blockJitter8312
end Latch
