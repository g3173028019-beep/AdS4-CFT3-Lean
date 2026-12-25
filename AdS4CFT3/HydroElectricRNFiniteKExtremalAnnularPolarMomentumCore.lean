import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularDarbouxIdentity
import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularRootRatios
/-!
# The genuine longitudinal master traces at small physical momentum

The polar plus-root trace diverges like 1/K in the standard
Robin chart. It is its scaled trace K G_P which has a finite
limit, rather than the unscaled master itself. The minus
root has finite trace. The exact physical Darboux equation
gives both limits from the already-normalized true axial
solutions; there is no assumed formal momentum expansion.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar Polar.Extremal

lemma annular_partner_den_reduced {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c) (s:ℂ):
    annularPartnerDenominator K c s=(b K c:ℂ)*extAxialAnnularGreen K c s-(K:ℂ)/2-s^2:=by
  have c0:=extremal_root_nonzero K0 rt
  have p:(b K c:ℂ)*((c/K:ℝ):ℂ)=(K:ℂ)/2:=by
    unfold b
    push_cast
    field_simp [ofReal_ne_zero.mpr K0.ne',ofReal_ne_zero.mpr c0]
  unfold annularPartnerDenominator
  linear_combination (norm:=ring) -p

def plusPolarTrace {K:ℝ} (K0:0<K) (s:ℂ):ℂ:=
  extPolarAnnularGreen K0 (roots (by norm_num:0≤(3:ℝ)) K0.le).1 s
def minusPolarTrace {K:ℝ} (K0:0<K) (s:ℂ):ℂ:=
  extPolarAnnularGreen K0 (roots (by norm_num:0≤(3:ℝ)) K0.le).2 s


end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
