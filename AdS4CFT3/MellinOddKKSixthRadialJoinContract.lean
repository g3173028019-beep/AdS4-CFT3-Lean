import AdS4CFT3.MellinOddKKSixthTriangle
import AdS4CFT3.MellinOddKKCertifiedRowPrefix
/-!
# Lightweight interface for the transported sixth-diagonal row

An installation restored from source-only incremental archives need
not replay earlier interpolation arithmetic to check the concatenation.
The only inputs to this interface are the exact propositions exported
by the archived degree-79 source batches. A separate physical module
supplies them by name; hence this parameterized theorem alone is not
listed as a fresh all-charge measurement.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialJoinContract
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval concatenate to_replays)
open MellinOddKKHigherRowCertificate (Replays)
theorem suffix
    (s54 : interval table 1 5 54 6) (s60 : interval table 1 5 60 6)
    (s66 : interval table 1 5 66 6) (s72 : interval table 1 5 72 6)
    (s78 : interval table 1 5 78 2) : interval table 1 5 54 26 :=
  concatenate s54 (concatenate s60 (concatenate s66 (concatenate s72 s78)))
theorem restored (v : interval table 1 5 0 54) (w : interval table 1 5 54 26) :
    Replays table 1 5 80 :=
  to_replays (concatenate v w)
end AdS4CFT3.MellinOddKKSixthRadialJoinContract
