import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter13112 :
    Part jitter 50 13112 (46784625505, 47528493296) (46770031452, 47545698531) := ⟨by decide +kernel⟩

private theorem segJitter13162 :
    Part jitter 50 13162 (46770031452, 47545698531) (46755827194, 47562574182) := ⟨by decide +kernel⟩

private theorem segJitter13212 :
    Part jitter 50 13212 (46755827194, 47562574182) (46742005236, 47579129123) := ⟨by decide +kernel⟩

private theorem segJitter13262 :
    Part jitter 50 13262 (46742005236, 47579129123) (46728558276, 47595372066) := ⟨by decide +kernel⟩

private theorem segJitter13312 :
    Part jitter 50 13312 (46728558276, 47595372066) (46715479221, 47611311552) := ⟨by decide +kernel⟩

private theorem segJitter13362 :
    Part jitter 50 13362 (46715479221, 47611311552) (46702761175, 47626955951) := ⟨by decide +kernel⟩

private theorem segJitter13412 :
    Part jitter 50 13412 (46702761175, 47626955951) (46690397428, 47642313485) := ⟨by decide +kernel⟩

private theorem segJitter13462 :
    Part jitter 50 13462 (46690397428, 47642313485) (46678381465, 47657392217) := ⟨by decide +kernel⟩

private theorem segJitter13512 :
    Part jitter 50 13512 (46678381465, 47657392217) (46666706957, 47672200065) := ⟨by decide +kernel⟩

private theorem segJitter13562 :
    Part jitter 50 13562 (46666706957, 47672200065) (46655367755, 47686744794) := ⟨by decide +kernel⟩

private theorem segJitter13612 :
    Part jitter 50 13612 (46655367755, 47686744794) (46644357890, 47701034028) := ⟨by decide +kernel⟩

private theorem segJitter13662 :
    Part jitter 50 13662 (46644357890, 47701034028) (46633671559, 47715075261) := ⟨by decide +kernel⟩

private theorem segJitter13712 :
    Part jitter 50 13712 (46633671559, 47715075261) (46623303149, 47728875847) := ⟨by decide +kernel⟩

private theorem segJitter13762 :
    Part jitter 50 13762 (46623303149, 47728875847) (46613247197, 47742443024) := ⟨by decide +kernel⟩

private theorem segJitter13812 :
    Part jitter 50 13812 (46613247197, 47742443024) (46603498414, 47755783888) := ⟨by decide +kernel⟩

private theorem segJitter13862 :
    Part jitter 50 13862 (46603498414, 47755783888) (46594051675, 47768905426) := ⟨by decide +kernel⟩

private theorem segJitter13912 :
    Part jitter 50 13912 (46594051675, 47768905426) (46584902015, 47781814504) := ⟨by decide +kernel⟩

private theorem segJitter13962 :
    Part jitter 50 13962 (46584902015, 47781814504) (46576044622, 47794517869) := ⟨by decide +kernel⟩

private theorem segJitter14012 :
    Part jitter 50 14012 (46576044622, 47794517869) (46567474838, 47807022173) := ⟨by decide +kernel⟩

private theorem segJitter14062 :
    Part jitter 50 14062 (46567474838, 47807022173) (46559188165, 47819333944) := ⟨by decide +kernel⟩

private theorem segJitter14112 :
    Part jitter 50 14112 (46559188165, 47819333944) (46551180244, 47831459617) := ⟨by decide +kernel⟩

private theorem segJitter14162 :
    Part jitter 50 14162 (46551180244, 47831459617) (46543446879, 47843405525) := ⟨by decide +kernel⟩

private theorem segJitter14212 :
    Part jitter 50 14212 (46543446879, 47843405525) (46535984002, 47855177905) := ⟨by decide +kernel⟩

private theorem segJitter14262 :
    Part jitter 50 14262 (46535984002, 47855177905) (46528787694, 47866782907) := ⟨by decide +kernel⟩

private theorem segJitter14312 :
    Part jitter 50 14312 (46528787694, 47866782907) (46521854183, 47878226588) := ⟨by decide +kernel⟩

private theorem segJitter14362 :
    Part jitter 50 14362 (46521854183, 47878226588) (46515179823, 47889514914) := ⟨by decide +kernel⟩

private theorem segJitter14412 :
    Part jitter 50 14412 (46515179823, 47889514914) (46508761112, 47900653781) := ⟨by decide +kernel⟩

private theorem segJitter14462 :
    Part jitter 50 14462 (46508761112, 47900653781) (46502594679, 47911648993) := ⟨by decide +kernel⟩

private theorem segJitter14512 :
    Part jitter 50 14512 (46502594679, 47911648993) (46496677291, 47922506279) := ⟨by decide +kernel⟩

private theorem segJitter14562 :
    Part jitter 50 14562 (46496677291, 47922506279) (46491005841, 47933231306) := ⟨by decide +kernel⟩

private theorem segJitter14612 :
    Part jitter 50 14612 (46491005841, 47933231306) (46485577349, 47943829653) := ⟨by decide +kernel⟩

private theorem segJitter14662 :
    Part jitter 50 14662 (46485577349, 47943829653) (46480388974, 47954306850) := ⟨by decide +kernel⟩

theorem blockJitter13112 :
    Part jitter 1600 13112 (46784625505, 47528493296) (46480388974, 47954306850) :=
  (chain (chain (chain (chain (chain segJitter13112 segJitter13162) (chain segJitter13212 segJitter13262)) (chain (chain segJitter13312 segJitter13362) (chain segJitter13412 segJitter13462))) (chain (chain (chain segJitter13512 segJitter13562) (chain segJitter13612 segJitter13662)) (chain (chain segJitter13712 segJitter13762) (chain segJitter13812 segJitter13862)))) (chain (chain (chain (chain segJitter13912 segJitter13962) (chain segJitter14012 segJitter14062)) (chain (chain segJitter14112 segJitter14162) (chain segJitter14212 segJitter14262))) (chain (chain (chain segJitter14312 segJitter14362) (chain segJitter14412 segJitter14462)) (chain (chain segJitter14512 segJitter14562) (chain segJitter14612 segJitter14662)))))

#print axioms blockJitter13112
end Latch
