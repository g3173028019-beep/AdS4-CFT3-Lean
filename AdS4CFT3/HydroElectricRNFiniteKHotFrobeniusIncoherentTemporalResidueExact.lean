import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusTemporalDensityResidue
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentResidue
/-!
# Actual incoherent pole physical density residue scales
The true negative-master residue tends to η. With ordinary
unit temporal sources, the density electric pole residue is
−ηK, mixed residues are order K², and energy response to
temporal metric is order K³. These differing scales follow
from the actual root product and exact UV trace map rather
than assigning a hydrodynamic susceptibility independently.
-/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotPhotonHydro HomogeneousStatic HotDarboux
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def incoherentTemporalResidue (a ν K:ℝ) (ha:0≤a) (hot:a<3) (ell:ℂ):Readout:=
  temporalColumns (K:ℂ) (minusDensityResidue (K:ℂ) (ν:ℂ)
    (rootP a K:ℂ) (rootM a K:ℂ) (-incoherentPoleResidue a K ha hot (ell*(K:ℂ))))

lemma incoherent_temporal_residue_scaled_exact {a ν K:ℝ} (ha:0<a) (hot:a<3) (ν0:ν≠0) (K0:0<K)
    (ell:ℂ):
    let c:ℂ:=rootP a K
    let e:ℂ:=rootM a K
    let r:= -incoherentPoleResidue a K ha.le hot (ell*(K:ℂ))
    let R:=incoherentTemporalResidue a ν K ha.le hot ell
    R.energyMetric/(K:ℂ)^3=(e/(K:ℂ))/(6*(c-e))*r∧
    R.energyElectric/(K:ℂ)^2= -4*(ν:ℂ)/(3*(c-e))*r∧
    R.densityMetric/(K:ℂ)^2=(a:ℂ)/(2*(ν:ℂ)*(c-e))*r∧
    R.densityElectric/(K:ℂ)=c/(c-e)*r:=by
  dsimp only
  let c:ℂ:=rootP a K
  let e:ℂ:=rootM a K
  let r:= -incoherentPoleResidue a K ha.le hot (ell*(K:ℂ))
  have P:c*e= -4*(a:ℂ)*(K:ℂ):=by dsimp [c,e];exact_mod_cast root_product ha.le K0.le
  have G:c-e≠0:=sub_ne_zero.mpr (by dsimp [c,e];exact_mod_cast (roots_order ha.le K0.le).2.2.ne')
  have n:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have h:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  unfold incoherentTemporalResidue temporalColumns minusDensityResidue
  simp only
  change (-(K:ℂ)*(-(K:ℂ)*e/(6*(c-e))*r))/(K:ℂ)^3=(e/(K:ℂ))/(6*(c-e))*r∧
    ((K:ℂ)*(-4*(K:ℂ)*(ν:ℂ)/(3*(c-e))*r))/(K:ℂ)^2= -4*(ν:ℂ)/(3*(c-e))*r∧
    (-(K:ℂ)*(c*e/(8*(ν:ℂ)*(c-e))*r))/(K:ℂ)^2=(a:ℂ)/(2*(ν:ℂ)*(c-e))*r∧
    ((K:ℂ)*(c/(c-e)*r))/(K:ℂ)=c/(c-e)*r
  refine ⟨?_,?_,?_,?_⟩
  · field_simp [h,G] <;>ring
  · field_simp [h,G] <;>ring
  · rw [P]
    field_simp [h,G,n] <;>ring
  · field_simp [h,G] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
