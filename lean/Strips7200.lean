import FastStrip
namespace Energy
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem chunk7200 : Batch 7200 40 ⟨true,7174855965439,12359⟩ ⟨true,7214966052621,12519⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7240 : Batch 7240 40 ⟨true,7214966052621,12519⟩ ⟨true,7255001907034,12679⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7280 : Batch 7280 40 ⟨true,7255001907034,12679⟩ ⟨true,7294433974925,12839⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7320 : Batch 7320 40 ⟨true,7294433974925,12839⟩ ⟨true,7332803511920,12999⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7360 : Batch 7360 40 ⟨true,7332803511920,12999⟩ ⟨true,7370169066412,13159⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7400 : Batch 7400 40 ⟨true,7370169066412,13159⟩ ⟨true,7406584488258,13319⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7440 : Batch 7440 40 ⟨true,7406584488258,13319⟩ ⟨true,7442099418510,13479⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7480 : Batch 7480 40 ⟨true,7442099418510,13479⟩ ⟨true,7476759716966,13639⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7520 : Batch 7520 40 ⟨true,7476759716966,13639⟩ ⟨true,7510607836772,13802⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7560 : Batch 7560 40 ⟨true,7510607836772,13802⟩ ⟨true,7543683153739,14002⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7600 : Batch 7600 40 ⟨true,7543683153739,14002⟩ ⟨true,7576022256818,14202⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7640 : Batch 7640 40 ⟨true,7576022256818,14202⟩ ⟨true,7607659205088,14402⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7680 : Batch 7680 40 ⟨true,7607659205088,14402⟩ ⟨true,7638625755784,14602⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7720 : Batch 7720 40 ⟨true,7638625755784,14602⟩ ⟨true,7668951567202,14802⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7760 : Batch 7760 40 ⟨true,7668951567202,14802⟩ ⟨true,7698664379747,15002⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7800 : Batch 7800 40 ⟨true,7698664379747,15002⟩ ⟨true,7727790177819,15202⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7840 : Batch 7840 40 ⟨true,7727790177819,15202⟩ ⟨true,7756353335034,15402⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7880 : Batch 7880 40 ⟨true,7756353335034,15402⟩ ⟨true,7784376744690,15617⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7920 : Batch 7920 40 ⟨true,7784376744690,15617⟩ ⟨true,7811881937313,15857⟩ :=
  batchOf (by decide +kernel)

private theorem chunk7960 : Batch 7960 40 ⟨true,7811881937313,15857⟩ ⟨true,7838889186759,16097⟩ :=
  batchOf (by decide +kernel)

theorem group7200 : Batch 7200 800 ⟨true,7174855965439,12359⟩ ⟨true,7838889186759,16097⟩ :=
  (compose (compose (compose (compose chunk7200 chunk7240) (compose chunk7280 (compose chunk7320 chunk7360))) (compose (compose chunk7400 chunk7440) (compose chunk7480 (compose chunk7520 chunk7560)))) (compose (compose (compose chunk7600 chunk7640) (compose chunk7680 (compose chunk7720 chunk7760))) (compose (compose chunk7800 chunk7840) (compose chunk7880 (compose chunk7920 chunk7960)))))

#print axioms group7200
end Energy
