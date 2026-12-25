import AdS4CFT3.MellinOddRRAllOddSeventhRawGrouped
/-!
# Exact normalized literal s19 RR source, all even spins

Reduce the eight genuine integer reciprocal labels to an exact
short rational function. The universal physical raw normalization
then supplies the relative original bare RR source. Lower physical
Ward ancestors have not been subtracted here.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhRawRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddHigherRawSpin (K)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
open MellinOddRRAllOddUniversalShortRawProjector (shortSum reciprocal)
open MellinOddRRAllOddRawSpinParity (rawSpin)
noncomputable section

def combination (J:ℚ):ℚ:=108864000*(12*J^14 + 1512*J^13 + 90662*J^12 + 3422952*J^11 + 90716066*J^10 + 1781193636*J^9 + 26663866976*J^8 + 308624744736*J^7 + 2772793293412*J^6 + 19240453423512*J^5 + 101598322639177*J^4 + 396742803878052*J^3 + 1087066269490135*J^2 + 1881144434645910*J + 1563606354932370)/((J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17))

def ratio (J:ℚ):ℚ:=25*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(12*J^14 + 1512*J^13 + 90662*J^12 + 3422952*J^11 + 90716066*J^10 + 1781193636*J^9 + 26663866976*J^8 + 308624744736*J^7 + 2772793293412*J^6 + 19240453423512*J^5 + 101598322639177*J^4 + 396742803878052*J^3 + 1087066269490135*J^2 + 1881144434645910*J + 1563606354932370)/(262144*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17))

end
end AdS4CFT3.MellinOddRRAllOddSeventhRawRatio
