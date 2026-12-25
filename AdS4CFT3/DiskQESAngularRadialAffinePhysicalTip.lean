import AdS4CFT3.DiskQESAngularRadialAffineAxisRegularity
import AdS4CFT3.AnnularRTMeridian
import Mathlib.Analysis.Calculus.LHopital

/-!
# Actual smooth-tip radial coefficient under continuous axial state input
With a supplied state source continuous at the physical
axis, the exact nonlinear solution has an actual finite
t-slope. Using the genuine physical meridian radius
ρ=exp(log R+h(t)) sqrt(1−t²), this yields the quadratic
tip coefficient relative to actual ρ² and a vanishing
first radial quotient. No fictitious t-axis Dirichlet
condition is introduced. For merely L² input only the
previous finite-height and weighted energy endpoint
conclusions are made.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem radial_affine_axis_height_quotient {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (C : ContinuousAt F 1):
    Tendsto (fun t=>(radialAffinePrimitive eps F t-radialAffinePrimitive eps F 1)/(t-1))
      (𝓝[<] (1:ℝ)) (𝓝 (-eps*F 1/2)) := by
  have L:=radial_affine_axis_finite_slope S C
  have H:=((radial_affine_primitive_continuous S).continuousAt (x:=(1:ℝ))).tendsto.mono_left
    (show (𝓝[<] (1:ℝ))≤𝓝 1 from nhdsWithin_le_nhds)
  have K:Tendsto (fun t:ℝ=>radialAffinePrimitive eps F t-radialAffinePrimitive eps F 1)
    (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa only [sub_self] using H.sub_const (radialAffinePrimitive eps F 1)
  have Z:Tendsto (fun t:ℝ=>t-1) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have R:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=continuous_id.continuousAt.continuousWithinAt.tendsto
    simpa only [sub_self] using R.sub_const (1:ℝ)
  apply HasDerivAt.lhopital_zero_left_on_Ioo (a:=0) zero_lt_one
    (fun t T=>(radial_affine_primitive_derivative S T).sub_const (radialAffinePrimitive eps F 1))
    (fun t T=>(hasDerivAt_id t).sub_const (1:ℝ)) (fun t T=>one_ne_zero) K Z
  have L0:Tendsto (fun t=>radialAffineNonlinearSlope eps F t) (𝓝[<] (1:ℝ)) (𝓝 (-eps*F 1/2)):=by
    apply L.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
    exact (radial_affine_primitive_derivative S T).deriv
  simpa only [div_one] using L0

theorem radial_affine_physical_tip_radius_positive {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (R : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    0<rho t (log R+radialAffinePrimitive eps F t):=
  mul_pos (exp_pos _) (sqrt_pos.mpr (ang_pos T))

theorem radial_affine_physical_tip_radius_zero {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (R : ℝ):
    Tendsto (fun t=>rho t (log R+radialAffinePrimitive eps F t)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have A:Continuous (fun t=>rho t (log R+radialAffinePrimitive eps F t)):=by
    unfold rho ang
    exact (continuous_exp.comp (continuous_const.add (radial_affine_primitive_continuous S))).mul
      (continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
  have L:=A.continuousAt (x:=(1:ℝ)) |>.tendsto.mono_left
    (show (𝓝[<] (1:ℝ))≤𝓝 1 from nhdsWithin_le_nhds)
  simpa [rho,ang] using L

theorem radial_affine_physical_tip_radius_ratio {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (R : ℝ):
    Tendsto (fun t=>(t-1)/(rho t (log R+radialAffinePrimitive eps F t))^2) (𝓝[<] (1:ℝ))
      (𝓝 (-1/(2*(exp (log R+radialAffinePrimitive eps F 1))^2))) := by
  have C0:ContinuousAt (fun t:ℝ=>-1/((exp (log R+radialAffinePrimitive eps F t))^2*(1+t))) (1:ℝ):=by
    have L:Continuous (fun t:ℝ=>exp (log R+radialAffinePrimitive eps F t)^2*(1+t)):=
      (((continuous_exp.comp (continuous_const.add (radial_affine_primitive_continuous S))).pow 2).mul
      (continuous_const.add continuous_id))
    have E:(exp (log R+radialAffinePrimitive eps F 1))^2*(1+1)≠0:=
      mul_ne_zero (pow_ne_zero _ (exp_pos _).ne') (by norm_num : (1:ℝ)+1≠0)
    exact (continuousAt_const (y:=(-1:ℝ))).div (L.continuousAt (x:=(1:ℝ))) E
  have L:=C0.tendsto.mono_left (show (𝓝[<] (1:ℝ))≤𝓝 1 from nhdsWithin_le_nhds)
  have E:-(1:ℝ)/((exp (log R+radialAffinePrimitive eps F 1))^2*(1+1))=
      -1/(2*(exp (log R+radialAffinePrimitive eps F 1))^2):=by ring
  rw [E] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  unfold rho ang
  rw [mul_pow,sq_sqrt (show 0≤1-t^2 from (ang_pos T).le)]
  rw [show 1-t^2=(1-t)*(1+t) by ring]
  field_simp [(sub_pos.mpr T.2).ne',(show 0<1+t by linarith only [T.1]).ne',(exp_pos _).ne'] <;>ring

theorem radial_affine_actual_physical_tip_coefficient {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (C : ContinuousAt F 1) (R : ℝ):
    Tendsto (fun t=>(radialAffinePrimitive eps F t-radialAffinePrimitive eps F 1)/
      (rho t (log R+radialAffinePrimitive eps F t))^2) (𝓝[<] (1:ℝ))
      (𝓝 (eps*F 1/(4*(exp (log R+radialAffinePrimitive eps F 1))^2))) := by
  have A:=radial_affine_axis_height_quotient S C
  have B:=radial_affine_physical_tip_radius_ratio S R
  have L:=A.mul B
  have E:(-eps*F 1/2)*(-1/(2*(exp (log R+radialAffinePrimitive eps F 1))^2))=
    eps*F 1/(4*(exp (log R+radialAffinePrimitive eps F 1))^2):=by
      field_simp [(exp_pos _).ne'] <;>ring
  rw [E] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  change ((radialAffinePrimitive eps F t-radialAffinePrimitive eps F 1)/(t-1))*
    ((t-1)/(rho t (log R+radialAffinePrimitive eps F t))^2)=_
  field_simp [(sub_ne_zero.mpr T.2.ne),(radial_affine_physical_tip_radius_positive S R T).ne'] <;>ring

#print axioms radial_affine_actual_physical_tip_coefficient
end AdS4CFT3.DiskQES.Angular
