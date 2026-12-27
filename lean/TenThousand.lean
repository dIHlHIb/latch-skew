import Draws0
import Draws10
import Draws20
import Draws30
import Draws40
import Draws50
import Draws60
import Draws70
import Draws80
import Draws90
import Draws100
import Draws110
import Draws120
import Draws130
import Draws140
import Draws150
import Draws160
import Draws170
import Draws180
import Draws190
import Draws200
import Draws210
import Draws220
import Draws230
import Draws240
import Draws250
import Draws260
import Draws270
import Draws280
import Draws290
import Draws300
import Draws310
import Draws320
import Draws330
import Draws340
import Draws350
import Draws360
import Draws370
import Draws380
import Draws390
import Draws400
import Draws410
import Draws420
import Draws430
import Draws440
import Draws450
import Draws460
import Draws470
import Draws480
import Draws490
namespace Draws
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem series : Series 500 initial state500 :=
  (plus (plus (plus (plus (plus checked0 (plus checked10 checked20)) (plus checked30 (plus checked40 checked50))) (plus (plus checked60 (plus checked70 checked80)) (plus checked90 (plus checked100 checked110)))) (plus (plus (plus checked120 (plus checked130 checked140)) (plus checked150 (plus checked160 checked170))) (plus (plus checked180 (plus checked190 checked200)) (plus (plus checked210 checked220) (plus checked230 checked240))))) (plus (plus (plus (plus checked250 (plus checked260 checked270)) (plus checked280 (plus checked290 checked300))) (plus (plus checked310 (plus checked320 checked330)) (plus checked340 (plus checked350 checked360)))) (plus (plus (plus checked370 (plus checked380 checked390)) (plus checked400 (plus checked410 checked420))) (plus (plus checked430 (plus checked440 checked450)) (plus (plus checked460 checked470) (plus checked480 checked490))))))

def sample (n : Nat) := draw (orbit initial (n/20)) (n%20)

theorem allDraws (n : Nat) (h : n < 10000) : Safe (sample n) :=
  series.holds _ (by omega) _ (by omega)

#print axioms series
#print axioms allDraws
end Draws
