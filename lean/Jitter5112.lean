import Part

namespace Latch
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem segJitter5112 :
    Part jitter 50 5112 (0, 0) (784586860, 0) := ⟨by decide +kernel⟩

private theorem segJitter5162 :
    Part jitter 50 5162 (784586860, 0) (1528224321, 0) := ⟨by decide +kernel⟩

private theorem segJitter5212 :
    Part jitter 50 5212 (1528224321, 0) (2233507554, 0) := ⟨by decide +kernel⟩

private theorem segJitter5262 :
    Part jitter 50 5262 (2233507554, 0) (2902826924, 0) := ⟨by decide +kernel⟩

private theorem segJitter5312 :
    Part jitter 50 5312 (2902826924, 0) (3538387729, 0) := ⟨by decide +kernel⟩

private theorem segJitter5362 :
    Part jitter 50 5362 (3538387729, 0) (4142227769, 0) := ⟨by decide +kernel⟩

private theorem segJitter5412 :
    Part jitter 50 5412 (4142227769, 0) (4716232887, 0) := ⟨by decide +kernel⟩

private theorem segJitter5462 :
    Part jitter 50 5462 (4716232887, 0) (5262150820, 0) := ⟨by decide +kernel⟩

private theorem segJitter5512 :
    Part jitter 50 5512 (5262150820, 0) (5781603576, 0) := ⟨by decide +kernel⟩

private theorem segJitter5562 :
    Part jitter 50 5562 (5781603576, 0) (6276098435, 0) := ⟨by decide +kernel⟩

private theorem segJitter5612 :
    Part jitter 50 5612 (6276098435, 0) (6747037918, 0) := ⟨by decide +kernel⟩

private theorem segJitter5662 :
    Part jitter 50 5662 (6747037918, 0) (7195728627, 0) := ⟨by decide +kernel⟩

private theorem segJitter5712 :
    Part jitter 50 5712 (7195728627, 0) (7623389245, 0) := ⟨by decide +kernel⟩

private theorem segJitter5762 :
    Part jitter 50 5762 (7623389245, 0) (8031157750, 0) := ⟨by decide +kernel⟩

private theorem segJitter5812 :
    Part jitter 50 5812 (8031157750, 0) (8420097908, 0) := ⟨by decide +kernel⟩

private theorem segJitter5862 :
    Part jitter 50 5862 (8420097908, 0) (8791205164, 0) := ⟨by decide +kernel⟩

private theorem segJitter5912 :
    Part jitter 50 5912 (8791205164, 0) (9145411961, 0) := ⟨by decide +kernel⟩

private theorem segJitter5962 :
    Part jitter 50 5962 (9145411961, 0) (9483592579, 0) := ⟨by decide +kernel⟩

private theorem segJitter6012 :
    Part jitter 50 6012 (9483592579, 0) (9806567513, 0) := ⟨by decide +kernel⟩

private theorem segJitter6062 :
    Part jitter 50 6062 (9806567513, 0) (10119667994, 3818579536) := ⟨by decide +kernel⟩

private theorem segJitter6112 :
    Part jitter 50 6112 (10119667994, 3818579536) (10454637666, 8459216150) := ⟨by decide +kernel⟩

private theorem segJitter6162 :
    Part jitter 50 6162 (10454637666, 8459216150) (10817819688, 12971542900) := ⟨by decide +kernel⟩

private theorem segJitter6212 :
    Part jitter 50 6212 (10817819688, 12971542900) (11210037449, 17374471821) := ⟨by decide +kernel⟩

private theorem segJitter6262 :
    Part jitter 50 6262 (11210037449, 17374471821) (11632512872, 21685675959) := ⟨by decide +kernel⟩

private theorem segJitter6312 :
    Part jitter 50 6312 (11632512872, 21685675959) (12086874191, 25921864781) := ⟨by decide +kernel⟩

private theorem segJitter6362 :
    Part jitter 50 6362 (12086874191, 25921864781) (12575176578, 30099036942) := ⟨by decide +kernel⟩

private theorem segJitter6412 :
    Part jitter 50 6412 (12575176578, 30099036942) (13099940123, 34232718225) := ⟨by decide +kernel⟩

private theorem segJitter6462 :
    Part jitter 50 6462 (13099940123, 34232718225) (13666846537, 38338210064) := ⟨by decide +kernel⟩

private theorem segJitter6512 :
    Part jitter 50 6512 (13666846537, 38338210064) (14289266941, 42430979023) := ⟨by decide +kernel⟩

private theorem segJitter6562 :
    Part jitter 50 6562 (14289266941, 42430979023) (14982449882, 46527088472) := ⟨by decide +kernel⟩

private theorem segJitter6612 :
    Part jitter 50 6612 (14982449882, 46527088472) (15762167171, 50642056184) := ⟨by decide +kernel⟩

private theorem segJitter6662 :
    Part jitter 50 6662 (15762167171, 50642056184) (16634604540, 54782240974) := ⟨by decide +kernel⟩

theorem blockJitter5112 :
    Part jitter 1600 5112 (0, 0) (16634604540, 54782240974) :=
  (chain (chain (chain (chain (chain segJitter5112 segJitter5162) (chain segJitter5212 segJitter5262)) (chain (chain segJitter5312 segJitter5362) (chain segJitter5412 segJitter5462))) (chain (chain (chain segJitter5512 segJitter5562) (chain segJitter5612 segJitter5662)) (chain (chain segJitter5712 segJitter5762) (chain segJitter5812 segJitter5862)))) (chain (chain (chain (chain segJitter5912 segJitter5962) (chain segJitter6012 segJitter6062)) (chain (chain segJitter6112 segJitter6162) (chain segJitter6212 segJitter6262))) (chain (chain (chain segJitter6312 segJitter6362) (chain segJitter6412 segJitter6462)) (chain (chain segJitter6512 segJitter6562) (chain segJitter6612 segJitter6662)))))

#print axioms blockJitter5112
end Latch
