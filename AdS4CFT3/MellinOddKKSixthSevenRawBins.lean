import AdS4CFT3.MellinOddKKSeventhStaggeredReadout
import AdS4CFT3.MellinOddKKSixthFullCharge5
import AdS4CFT3.MellinOddKKSixthFullCharge49
/-!
# Actual seven distinct CFT charge bins in the sixth fixed-shell difference

The raw readout below contains no preinserted closed H₁,…,H₅.
Every one of the seven bin amplitudes is its full primary projection
times its own charge-changing contact/Einstein vertex. At b=1 and b=23
the new sixth scalars at p=5 and 49 and the older fifth triangle
already determine the entire number, without extrapolating to p=∞.
-/
namespace AdS4CFT3.MellinOddKKSixthSevenRawBins
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthFiniteSource (Archive)
open MellinOddKKSixthTriangle (table)
open MellinOddKKSeventhStaggeredReadout (stencil locality)

def measured (b:ℕ):ℚ:=stencil (fun k j=>spectrum (oddCharge k) j 0) b 6
def calibrated (b:ℕ):ℚ:=stencil (fun k j=>table (oddCharge k) j 0) b 6

theorem at_charge (b:ℕ) (upper:spectrum (oddCharge b) 6 0=table (oddCharge b) 6 0)
    (fifth:∀k j,j≤5→spectrum (oddCharge k) j 0=MellinOddKKFifthTriangle.table (oddCharge k) j 0):
    measured b=calibrated b:=by
  apply locality
  intro j d
  by_cases E:j=6
  · subst j;simpa using upper
  · have one:j≤5:=by omega
    rw [fifth _ _ one,MellinOddKKSixthTriangle.lower _ _ _ (by omega)]

theorem old_bins (H:∀p:ℚ,1<p→Archive p) (k j:ℕ) (d:j≤5):
    spectrum (oddCharge k) j 0=MellinOddKKFifthTriangle.table (oddCharge k) j 0:=by
  have r:1<oddCharge k:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) k]
  exact (H _ r).lower j 0 (by omega)

theorem first_new (H:∀p:ℚ,1<p→Archive p):measured 1=4617862327296/2688941255:=by
  have upper:spectrum (oddCharge 1) 6 0=table (oddCharge 1) 6 0:=by
    rw [show oddCharge 1=5 by norm_num [oddCharge]]
    exact MellinOddKKSixthFullCharge5.actual (H _ (by norm_num)) 6 0 (by decide)
  rw [at_charge _ upper (old_bins H)]
  decide +kernel

theorem far_new (H:∀p:ℚ,1<p→Archive p):measured 23=2443981451829195776/10705337196401001:=by
  have upper:spectrum (oddCharge 23) 6 0=table (oddCharge 23) 6 0:=by
    rw [show oddCharge 23=49 by norm_num [oddCharge]]
    exact MellinOddKKSixthFullCharge49.actual (H _ (by norm_num)) 6 0 (by decide)
  rw [at_charge _ upper (old_bins H)]
  decide +kernel
#print axioms first_new
#print axioms far_new
end AdS4CFT3.MellinOddKKSixthSevenRawBins
