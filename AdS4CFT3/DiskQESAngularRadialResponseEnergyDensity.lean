import AdS4CFT3.DiskQESAngularRadialAffineResponseLipschitz
import AdS4CFT3.DiskQESAngularRadialAffinePhysicalGraph

/-!
# Exact nonlinear radial response is Lipschitz in physical weighted energy
The small-source inverse current derivative gives a
stronger bound than the unweighted integrable slope
difference alone. For the actual two physical slopes,
p(t)|v_F′−v_G′|² ≤ 4ε²‖F−G‖₂² t². The degenerating
axis is therefore harmless in the genuine weighted
physical energy norm. This estimate holds for the exact
nonlinear surfaces and does not assume H¹ coercivity
of the area functional on arbitrary competitors.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_radial_affine_slope_difference_energy_bound {eps : ℝ} {F G : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (T : SmallRadialAffineState eps G)
    (A : eps*radialAffineSourceNorm F≤1/2) (B : eps*radialAffineSourceNorm G≤1/2)
    {t : ℝ} (X : t∈Ioo (0:ℝ) 1):
    radialWeight t*(radialAffineChartSlope eps F t-radialAffineChartSlope eps G t)^2≤
      4*(eps*radialAffineSourceNorm (F-G))^2*t^2 := by
  rw [radial_affine_chart_slope_interior X,radial_affine_chart_slope_interior X]
  unfold radialAffineNonlinearSlope
  let a:=eps*radialAffineSourceNorm (F-G)
  have A0:0≤a:=mul_nonneg S.epsNonneg (radial_affine_source_norm_nonneg _)
  have P:0<radialWeight t:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have U:=exact_radial_inverse_half_ball_lipschitz X
    (radial_affine_source_half_current_bound S A X) (radial_affine_source_half_current_bound T B X)
  rw [actual_radial_affine_current_sub S T X] at U
  have W:=radial_affine_current_tail_bound S.epsNonneg (S.sourceL2.sub T.sourceL2) X
  have C:0≤2/radialWeight t:=by positivity
  have L:=U.trans (mul_le_mul_of_nonneg_left W C)
  let d:=exactRadialInverseSlope t (radialAffineStateCurrent eps F t)-
      exactRadialInverseSlope t (radialAffineStateCurrent eps G t)
  change |d|≤(2/radialWeight t)*(a*sqrt (1-t)) at L
  have Q:0≤(2/radialWeight t)*(a*sqrt (1-t)):=by positivity
  have E:=(sq_le_sq₀ (abs_nonneg d) Q).mpr L
  rw [sq_abs,mul_pow,div_pow,mul_pow,sq_sqrt (sub_nonneg.mpr X.2.le)] at E
  have E0: d^2*radialWeight t^2≤4*a^2*(1-t):=by
    apply (le_div_iff₀ (sq_pos_of_pos P)).mp
    convert E using 1 <;>ring
  have R:0<1+t:=by linarith only [X.1]
  have D:(1-t)/radialWeight t=t^2/(1+t):=by
    unfold radialWeight ang
    rw [show 1-t^2=(1-t)*(1+t) by ring]
    field_simp [X.1.ne',(sub_pos.mpr X.2).ne',R.ne'] <;>ring
  have V:radialWeight t*d^2≤4*a^2*((1-t)/radialWeight t):=by
    rw [show 4*a^2*((1-t)/radialWeight t)=4*a^2*(1-t)/radialWeight t by ring]
    apply (le_div_iff₀ P).mpr
    convert E0 using 1 <;>ring
  rw [D] at V
  change radialWeight t*d^2≤4*a^2*t^2
  exact V.trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ R).mpr (by nlinarith only [mul_nonneg (sq_nonneg t) X.1.le]))
    (by positivity))

theorem actual_radial_graph_weighted_difference_energy_density {eps : ℝ} {F G : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (T : SmallRadialAffineState eps G)
    (A : eps*radialAffineSourceNorm F≤1/2) (B : eps*radialAffineSourceNorm G≤1/2)
    {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    (physicalWeightedR (radialAffinePhysicalGraph eps F) x-
      physicalWeightedR (radialAffinePhysicalGraph eps G) x)^2≤
      4*(eps*radialAffineSourceNorm (F-G))^2*x.1^2 := by
  unfold physicalWeightedR
  rw [show measuredGraphR (radialAffinePhysicalGraph eps F) x=radialAffineChartSlope eps F x.1 from
    radial_affine_graph_radial S X x.2,
    show measuredGraphR (radialAffinePhysicalGraph eps G) x=radialAffineChartSlope eps G x.1 from
    radial_affine_graph_radial T X x.2,←mul_sub,mul_pow,sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le)]
  exact actual_radial_affine_slope_difference_energy_bound S T A B X

#print axioms actual_radial_affine_slope_difference_energy_bound
#print axioms actual_radial_graph_weighted_difference_energy_density
end AdS4CFT3.DiskQES.Angular
