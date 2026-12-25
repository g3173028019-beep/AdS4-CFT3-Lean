import AdS4CFT3.MellinOddKKTwist27SpectrumResumed
import AdS4CFT3.MellinOddKKTwist27Charge3Depth7Resumed
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Resumed
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Resumed
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Resumed
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Resumed
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Resumed
import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Resumed
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Resumed
/-!
# Exact missing τ27 row exports from newly checked residuals
The fields are only the already checked historical strips and candidate
conversion. Each field occurs verbatim in a new resumed row theorem.
-/
namespace AdS4CFT3.MellinOddKKTwist27NewRowsResumed
open MellinOddKKNormalizedTrialRows (band strip)
open MellinOddKKTwist27SourceGrid
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKTwist27SpectrumResumed (NewRows)
structure SavedPieces : Prop where
  conversion : MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.SavedConversion
  p3q77B0 : band grid 3 7 5 0 1=1390917126111406687695409597/16393693833676390201659752448000
  p3q77B1 : band grid 3 7 5 1 1=14528580531506816352190277743/64919027581358505198572619694080
  p3q77B4 : band grid 3 7 5 4 2=15255822023072945065914683/106920366451502684420702208000
  p3q77B6 : band grid 3 7 5 6 1=432544485285574493/68456013404139096637440
  p3q88B0K0 : strip grid 3 8 4 0 0 2=-50432304929801505975/27088273838181172903936
  p3q88B4 : band grid 3 8 4 4 2=4070992360449561557298376499/77230793474634776577846433284096
  p3q88B6 : band grid 3 8 4 6 2=89711034079747889641328809/19801361111039172119746138079232
  p3q99B6 : band grid 3 9 3 6 3=64501750121112062394333297023/28089417504226859385949384731525120
  p3q1010B6 : band grid 3 10 2 6 3=199837957098026288862539352145/210252691851707758559466121284550656
  p3q1010B9 : band grid 3 10 2 9 1=901808923996359129875/193520117894563227669255684096
  p3q1111B9 : band grid 3 11 1 9 2=3168253310057335749702130843/854536881288826039022315068037529600
  p3q1212B9 : band grid 3 12 0 9 3=18271059161912966494768804215751/10058034733544290229457572527796649984000
  p5q1010B6 : MellinOddKKClosedRadialBands.band next5 5 10 1 6 3=505482172429207173845392634905979/1542049113385112567672503972050606489600
  p5q1010B9 : MellinOddKKClosedRadialBands.band next5 5 10 1 9 1=1920929880213996130721/995436503866655752082318950400
  p5q1111B9 : MellinOddKKClosedRadialBands.band next5 5 11 0 9 2=194395760080071028819425648289/6518023660850994532338576666918912000

theorem rows (saved : SavedPieces) : NewRows where
  p3q7 := MellinOddKKTwist27Charge3Depth7Resumed.original saved.conversion saved.p3q77B0 saved.p3q77B1 saved.p3q77B4 saved.p3q77B6
  p3q8 := MellinOddKKTwist27Charge3Depth8Resumed.original saved.conversion saved.p3q88B0K0 saved.p3q88B4 saved.p3q88B6
  p3q9 := MellinOddKKTwist27Charge3Depth9Resumed.original saved.conversion saved.p3q99B6
  p3q10 := MellinOddKKTwist27Charge3Depth10Resumed.original saved.conversion saved.p3q1010B6 saved.p3q1010B9
  p3q11 := MellinOddKKTwist27Charge3Depth11Resumed.original saved.conversion saved.p3q1111B9
  p3q12 := MellinOddKKTwist27Charge3Depth12Resumed.original saved.conversion saved.p3q1212B9
  p5q10 := MellinOddKKTwist27Charge5Depth10Resumed.original saved.p5q1010B6 saved.p5q1010B9
  p5q11 := MellinOddKKTwist27Charge5Depth11Resumed.original saved.p5q1111B9
#print axioms rows
end AdS4CFT3.MellinOddKKTwist27NewRowsResumed
