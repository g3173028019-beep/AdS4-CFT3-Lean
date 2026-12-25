import AdS4CFT3.ThermalHairHomogeneousActualRealSourceDeterminant
import AdS4CFT3.ThermalHairHomogeneousStaticGibbsSignature

/-! # Actual finite-hair thermodynamic source Gibbs signature

The real independent static matrix satisfies the genuine radial
Maxwell relation and is nondegenerate exactly when the actual
physical canonical source determinant is nonzero. Consequently
the negative Gibbs source-coordinate quadratic form is equivalent
to the positive physical entropy/vev state quadratic form and
its exact local sign conditions. This is a rigorous thermodynamic
test for the genuine static response, not a global nonlinear
thermodynamic phase or all-mode dynamical stability claim.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency

theorem StaticMetricBasis.actual_source_Gibbs_negative_sign_iff
    {P:PhysicalWeylProblem} (M:StaticMetricBasis P)
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G)
    (an:M.boundary.αa.re≠0)
    (dn:(M.thermalSourceMatrix A.k d₀ l p₀ κ).det≠0):
    let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
    (∀t j:ℝ,t≠0∨j≠0→H.gibbsQuadratic t j<0)↔
      0<H.ja/H.αa∧0< -H.det/H.αa:=by
  let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
  have sn:0<H.σ:=div_pos vp (mul_pos gp T.gravity)
  have Np:0<H.N:=mul_pos B.gpos (div_pos vp (mul_pos (mul_pos (by norm_num) Real.pi_pos) gp))
  have hd:H.det≠0:=(M.actual_real_source_det_nonzero_iff A B T κ vol G).mpr dn
  have Q:=H.gibbs_state_opposite_definiteness sn.ne' Np.ne' an hd
    (M.actual_real_state_reciprocity A B T κ vol G gp.ne')
  exact Q.trans (M.actual_static_state_positive_sign_iff A B T κ vol G vp gp an)

#print axioms StaticMetricBasis.actual_source_Gibbs_negative_sign_iff
end AdS4CFT3.Scalar.Thermal.Homogeneous
