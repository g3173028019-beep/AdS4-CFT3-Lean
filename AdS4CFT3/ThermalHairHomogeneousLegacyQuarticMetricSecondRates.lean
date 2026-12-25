import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalInputs
import AdS4CFT3.ThermalHairHomogeneousBFBackgroundLapseSecondRate
import AdS4CFT3.ThermalHairHomogeneousConstraintGeometryRealJets

/-! # Derive the exact hyperbolic curvature metric rates of the original family

The lapse contributes no order-r⁻² term. Since the finite
renormalized BF energy implies m/r→0, the original blackening
gives r²(S/r²−1)→−1. The physical Schur ell limit then implies
r(Z−2r)→0. These stronger true geometry rates give the
GeometricRates needed by the actual analytic positive harmonic
source construction without extra UV smoothness assumptions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem legacy_speed_second_radius_rate {D F m:ℝ→ℝ}
    (D1:Tendsto D atTop (𝓝 1))
    (D2:Tendsto (fun r=>r^2*(D r-1)) atTop (𝓝 0))
    (M:Tendsto (fun r=>m r/r) atTop (𝓝 0))
    (E:∀ᶠ r in atTop,F r=r^2-1-2*m r/r):
    Tendsto (fun r=>r^2*(legacyArealSpeed D F r/r^2-1)) atTop (𝓝 (-1)):=by
  have q:=D2.sub (D1.mul ((M.const_mul 2).const_add 1))
  simp only [mul_zero,zero_add,add_zero,one_mul,zero_sub] at q
  apply q.congr'
  filter_upwards [E,eventually_gt_atTop (0:ℝ)] with r e rp
  unfold legacyArealSpeed
  rw [e]
  field_simp [rp.ne'] <;> ring

theorem physical_redshift_second_radius_rate {D S Z:ℝ→ℝ} {lam:ℝ}
    (D1:Tendsto D atTop (𝓝 1))
    (S2:Tendsto (fun r=>r^2*(S r/r^2-1)) atTop (𝓝 (-1)))
    (E:Tendsto (fun r=>ellR r (D r) (S r) (Z r) lam) atTop (𝓝 (lam+2))):
    Tendsto (fun r=>r*(Z r-2*r)) atTop (𝓝 0):=by
  have L:=((S2.const_mul 2).add E).sub (D1.const_mul lam)
  rw [show 2*(-1)+(lam+2)-lam*1=0 by ring] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold ellR
  field_simp [rp.ne'] <;> ring

namespace LegacyQuarticPhysicalInputs
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
include I A

theorem actual_lapse_second_rate:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    Tendsto (fun r=>r^2*(P.d r-1)) atTop (𝓝 0):=by
  have G:=legacy_actual_Weyl_background_constraint_geometry A I.blackPos lam μ
  have J:=actual_real_constraint_first_jets G
  obtain ⟨_,N⟩:=strong_BF_amplitude_rates I.scalePos I.valueBF I.normalBF
  exact physical_lapse_second_radius_rate J.lapse I.lapseUV (scaled_decay_unweighted N)

theorem actual_speed_second_rate:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    Tendsto (fun r=>r^2*(P.s r/r^2-1)) atTop (𝓝 (-1)):=
  legacy_speed_second_radius_rate I.lapseUV (I.actual_lapse_second_rate A)
    (I.ends A).sublinear_mass (Eventually.of_forall fun _=>rfl)

theorem actual_redshift_second_rate:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    Tendsto (fun r=>r*(P.Z r-2*r)) atTop (𝓝 0):=
  physical_redshift_second_radius_rate I.lapseUV (I.actual_speed_second_rate A) (I.ends A).actual_ell_UV

end LegacyQuarticPhysicalInputs

#print axioms LegacyQuarticPhysicalInputs.actual_speed_second_rate
#print axioms LegacyQuarticPhysicalInputs.actual_redshift_second_rate
end AdS4CFT3.Scalar.Thermal.Homogeneous
