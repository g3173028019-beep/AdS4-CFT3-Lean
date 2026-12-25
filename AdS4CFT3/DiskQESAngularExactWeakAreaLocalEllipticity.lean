import AdS4CFT3.DiskQESAngularExactWeakAreaSecondVariation
import AdS4CFT3.DiskQESAngularRadialQuadraticFeedback
import AdS4CFT3.DiskQESAngularRadialAffinePhysicalGraph

/-!
# True finite-slope ellipticity of the exact area Hessian
When the actual measured physical gradient satisfies
t²|u|²≤1 almost everywhere, the exact nonlinear Hessian
has quadratic lower bound ‖v‖²/3 against every complete
weak physical direction. This is a genuine local
second-variation estimate, distinct from global area
coercivity (which fails). In particular the actual
half-subcritical small radial source solution satisfies
the finite-slope hypothesis by its exact inverse-current
energy bound, including the degenerate physical axis.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_area_hessian_lower_unit_scaled_slope {t r a v w : ℝ}
    (B : t^2*(r^2+a^2)≤1):
    (v^2+w^2)/3≤actualAreaLineHessian t r a v w 0 := by
  let z:=sqrt (1+t^2*(r^2+a^2))
  have P:0<1+t^2*(r^2+a^2):=by positivity
  have Z:0<z:=sqrt_pos.mpr P
  have E:z^2=1+t^2*(r^2+a^2):=sq_sqrt P.le
  have B2:z^2≤2:=by linarith only [E,B]
  have Z2:z≤3/2:=by
    apply (sq_le_sq₀ Z.le (by norm_num)).mp
    linarith only [B2]
  have L:z^3≤3:=by
    nlinarith only [mul_le_mul_of_nonneg_left Z2 (sq_nonneg z),
      mul_le_mul_of_nonneg_left B2 (by norm_num : 0≤(3/2:ℝ))]
  have D:=actual_area_line_hessian_lower t r a v w 0
  simp only [zero_mul,add_zero] at D
  exact (div_le_div_of_nonneg_left (by positivity : 0≤v^2+w^2) (pow_pos Z _) L).trans D

theorem actual_weak_area_local_hessian_ellipticity {u : DiskEnergyHilbert} (v : DiskEnergyHilbert)
    (B : ∀ᵐx ∂diskMeasure,x.1^2*((u 0 x)^2+(u 1 x)^2)≤1):
    ‖v‖^2/3≤actualWeakAreaSecondVariation u v := by
  have I:Integrable (fun x=>(v 0 x)^2+(v 1 x)^2) diskMeasure:=
    (Lp.memLp (v 0)).integrable_sq.add (Lp.memLp (v 1)).integrable_sq
  have E:(∫x,((v 0 x)^2+(v 1 x)^2)/3 ∂diskMeasure)=‖v‖^2/3:=by
    rw [integral_div,integral_add (Lp.memLp (v 0)).integrable_sq (Lp.memLp (v 1)).integrable_sq,
      ←disk_L2_norm_sq_integral,←disk_L2_norm_sq_integral,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  rw [←E]
  unfold actualWeakAreaSecondVariation
  apply integral_mono_ae (I.div_const 3) (actual_weak_area_second_density_integrable u v)
  filter_upwards [B] with x X
  exact actual_area_hessian_lower_unit_scaled_slope X

theorem actual_half_source_radial_scaled_slope_bound {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (A : eps*radialAffineSourceNorm F≤1/2):
    let H:=radial_affine_graph_physical S
    let u:=diskEnergyVector H
    ∀ᵐx ∂diskMeasure,x.1^2*((u 0 x)^2+(u 1 x)^2)≤1 := by
  dsimp only
  let h:=radialAffinePhysicalGraph eps F
  let H:=radial_affine_graph_physical S
  let u:=diskEnergyVector H
  have R:((u 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR h:=(physical_weighted_R_memLp H).coeFn_toLp
  have Q:((u 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA h:=(physical_weighted_A_memLp H).coeFn_toLp
  filter_upwards [R,Q,ae_actual_depth] with x R0 Q0 X
  change x.1^2*((u 0 x)^2+(u 1 x)^2)≤1
  rw [R0,Q0]
  unfold physicalWeightedR physicalWeightedA measuredGraphR measuredGraphA
  rw [radial_affine_graph_radial S X,radial_affine_graph_angular,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,
    mul_pow,sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le)]
  have E:=radial_affine_actual_slope_energy_bound S X
  have L:=actual_half_source_slope_energy_scale_le_one S A
  have L0:=radial_affine_slope_energy_scale_nonneg S
  have J: (radialAffineSlopeEnergyScale eps F)^2≤1:=by
    have U:=(sq_le_sq₀ L0 (by norm_num : 0≤(1:ℝ))).mpr L
    simpa only [one_pow] using U
  have V:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
  have W:=E.trans (mul_le_mul J V (sq_nonneg _) (by norm_num))
  rw [one_mul] at W
  exact mul_le_one₀ V (mul_nonneg (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le) (sq_nonneg _)) W

theorem actual_half_source_radial_area_second_variation_lower {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (A : eps*radialAffineSourceNorm F≤1/2)
    (v : DiskEnergyHilbert):
    ‖v‖^2/3≤actualWeakAreaSecondVariation (diskEnergyVector (radial_affine_graph_physical S)) v :=
  actual_weak_area_local_hessian_ellipticity v (actual_half_source_radial_scaled_slope_bound S A)

#print axioms actual_weak_area_local_hessian_ellipticity
#print axioms actual_half_source_radial_area_second_variation_lower
end AdS4CFT3.DiskQES.Angular
