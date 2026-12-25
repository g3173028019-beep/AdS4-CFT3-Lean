import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalBackground

/-! # Original physical numerator and speed derivative at the regular tip

For the genuine static quartic areal family take the
common-zero fluxes A=r²Sφ_r and B=r²S. Their derivatives
f=r²D V′ and g=rS+r²D(3r−r⁻¹−2γrV) have *regular*
radial derivatives that involve no φ_rr and no inverse S.
This is the necessary exact physical input for the joint
mean value cancellation controlling φ_rr at the moving tip.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

def tipFluxNumerator (γ:ℝ) (D F φ:ℝ→ℝ) (r:ℝ):ℝ:=
  r^2*legacyArealSpeed D F r*deriv φ r

def tipFluxDenominator (D F:ℝ→ℝ) (r:ℝ):ℝ:=r^2*legacyArealSpeed D F r

def tipFluxF (D b:ℝ→ℝ) (r:ℝ):ℝ:=r^2*D r*b r

def tipFluxG (γ:ℝ) (D F V:ℝ→ℝ) (r:ℝ):ℝ:=
  r*legacyArealSpeed D F r+r^2*D r*legacyArealDrive γ V r

def tipFluxFPrime (γ:ℝ) (D p b M:ℝ→ℝ) (r:ℝ):ℝ:=
  2*r*D r*b r+r^2*(γ*r*D r*(p r)^2)*b r+r^2*D r*M r*p r

def tipDrivePrime (γ:ℝ) (V b p:ℝ→ℝ) (r:ℝ):ℝ:=3+1/r^2-2*γ*V r-2*γ*r*b r*p r

def tipFluxGPrime (γ:ℝ) (D F V b p:ℝ→ℝ) (r:ℝ):ℝ:=
  legacyArealSpeed D F r+r*(D r*legacyArealDrive γ V r-legacyArealSpeed D F r/r)+
    2*r*D r*legacyArealDrive γ V r+r^2*(γ*r*D r*(p r)^2)*legacyArealDrive γ V r+
      r^2*D r*tipDrivePrime γ V b p r

theorem original_quartic_tip_flux_radial_jets
    {R γ t h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    {r:ℝ} (hr:R<r):
    let D:=qBFMetricLapse χ t
    let F:=qBFMetricBlack m t
    let Φ:=qBFFamilySlice φ t
    let p:=deriv Φ
    let V:=fun r=>qBFPotential h (Φ r)
    let b:=fun r=>qBFQuarticForce h (Φ r)
    let M:=fun r=>qBFQuarticCurvature h (Φ r)
    HasDerivAt (tipFluxNumerator γ D F Φ) (tipFluxF D b r) r∧
    HasDerivAt (tipFluxDenominator D F) (tipFluxG γ D F V r) r∧
    HasDerivAt (tipFluxF D b) (tipFluxFPrime γ D p b M r) r∧
    HasDerivAt (tipFluxG γ D F V) (tipFluxGPrime γ D F V b p r) r:=by
  dsimp only
  let D:=qBFMetricLapse χ t
  let F:=qBFMetricBlack m t
  let Φ:=qBFFamilySlice φ t
  let p:=deriv Φ
  let V:=fun r=>qBFPotential h (Φ r)
  let b:=fun r=>qBFQuarticForce h (Φ r)
  let M:=fun r=>qBFQuarticCurvature h (Φ r)
  have rp:=A.radius.trans hr
  have S:=legacy_areal_speed_radial_jet A hr
  have dj:HasDerivAt D (γ*r*D r*(p r)^2) r:=by
    apply (A.background.lapse r hr).congr_deriv
    change γ*r*(p r)^2*D r=_
    ring
  have pj:HasDerivAt Φ (p r) r:=(qBFrad_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have Vj:HasDerivAt V (b r*p r) r:=(qBFPotential_to_force h (Φ r)).comp r pj
  have bj:HasDerivAt b (M r*p r) r:=(qBFForce_to_curvature h (Φ r)).comp r pj
  have idj:=hasDerivAt_id' r
  have drive:HasDerivAt (legacyArealDrive γ V) (tipDrivePrime γ V b p r) r:=by
    convert (((idj.const_mul 3).sub (hasDerivAt_inv rp.ne')).sub ((idj.fun_mul Vj).const_mul (2*γ))) using 1
    · funext x;unfold legacyArealDrive;simp only [Pi.sub_apply];ring
    · dsimp [tipDrivePrime];field_simp [rp.ne'] <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · have K:=A.background.kg r hr
    convert K using 1
    · funext r
      unfold tipFluxNumerator qBFRadialMomentum legacyArealSpeed
      ring
    · unfold tipFluxF qBFFamilySlice
      ring
  · apply ((idj.fun_pow 2).fun_mul S).congr_deriv
    norm_num
    unfold tipFluxG qBFFamilySlice
    field_simp [rp.ne'] <;> ring
  · apply (((idj.fun_pow 2).fun_mul dj).fun_mul bj).congr_deriv
    unfold tipFluxFPrime
    ring
  · apply ((idj.fun_mul S).fun_add (((idj.fun_pow 2).fun_mul dj).fun_mul drive)).congr_deriv
    dsimp [tipFluxGPrime,D,F,V,b,p,Φ,qBFFamilySlice]
    ring

#print axioms original_quartic_tip_flux_radial_jets
end AdS4CFT3.Scalar.Thermal.Homogeneous

