import AdS4CFT3.HydroElectricRNFourthBoundaryControl
import AdS4CFT3.HydroElectricRNBoundaryApproximation

/-!
# The sixth coefficient in the actual physical RN master response

The polynomial sheet relation is the eigenvalue equation for the
charged gravitational/electric radial mixture. The retarded solution
is not assumed analytic near inverse frequency zero: it is controlled
there by normalized horizon data and finite-order radial error estimates.
-/
noncomputable section
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN

theorem master_sixth {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3) (k m : ℝ) (mn : m≠0)
    (sheet : m^2=3*(1+a)*m+4*a*k) {s : ι→ℂ} (hs : ∀i,0≤(s i).re) (big : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>(master ha k m (hs i)-Transfer.masterJet a k m (s i)⁻¹)/((s i)⁻¹)^6) l (𝓝 (modalSixth a k m)) := by
  have sc:(m:ℂ)^2=3*(1+(a:ℂ))*(m:ℂ)+4*(a:ℂ)*(k:ℂ) := by exact_mod_cast sheet
  have b:(Optical.B k m:ℂ)*(m:ℂ)=(k:ℂ)^2/2 := by unfold Optical.B; push_cast; field_simp [mn]
  have sm:Tendsto (fun i=>(s i)⁻¹) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp big)
  have nn:∀ᶠ i in l,(s i)⁻¹≠0 := (big.eventually_gt_atTop 0).mono fun i p=>inv_ne_zero (norm_pos_iff.mp p)
  have h:=sixth_from_current b sc sm nn (Intrinsic.fourth_from_wave ha k m hs big (fun i=>Intrinsic.global_ingoing_wave ha k m (hs i)))
  obtain ⟨C,_,S,_,B⟩:=Intrinsic.trace_estimate ha k m
  apply h.congr'; filter_upwards [big.eventually_gt_atTop 0,big.eventually_gt_atTop S] with i p large
  have y:= (B _ _ _ (hs i) large (Intrinsic.global_ingoing_wave ha k m (hs i))).1
  have yn:GlobalRN.source ha k m (hs i)≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans y)
  rw [actual_normalization ha (hs i) (norm_pos_iff.mp p) k m yn]; rfl

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
