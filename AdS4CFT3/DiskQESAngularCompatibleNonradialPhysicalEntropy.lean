import AdS4CFT3.DiskQESAngularCompatibleNonradialExactQES
import AdS4CFT3.DiskQESAngularExactQESDirectCutoffMinimum
import AdS4CFT3.DiskQESAngularExactWeakAreaLocalEllipticity

/-!
# Actual direct physical entropy and local ellipticity of the compatible nonradial QES
The original compact-anchored graph constructed from
compatible true fluxes has a genuine cubic conformal
trace and exact measured derivatives. Its physical-z
area finite part plus the actual affine state entropy
therefore converges and minimizes against all admissible
canonical-height competitors. The actual half-saturation
condition additionally gives the local full two-component
scaled-slope bound and hence true physical area Hessian
ellipticity, without any global H¹ coercivity assumption.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem physical_graph_uniform_half_trace_of_cubic {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|h t φ|≤C*t*sqrt t := by
  obtain ⟨C,C0,B⟩:=H.uvCubic
  refine ⟨C,C0,?_⟩
  intro t T φ
  have A:t≤sqrt t:=by
    apply (sq_le_sq₀ T.1 (sqrt_nonneg _)).mp
    rw [sq_sqrt T.1]
    nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1]
  have D:t^2≤sqrt t:=(by nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1] : t^2≤t).trans A
  have E:t^3≤t*sqrt t:=by
    calc
      t^3=t*t^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_left D T.1
  exact (B t T φ).trans ((mul_le_mul_of_nonneg_left E C0).trans_eq (by ring))

def compatibleNonradialPhysicalRegulatedEntropy {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (eps p : ℝ):ℝ :=
  let h:=compatibleNonradialFluxGraph a J K
  let H:=compatible_nonradial_flux_graph_physical S
  let P:=compatible_nonradial_flux_graph_periodic S
  fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h)/eps-
    2*π/(p*eps)+compatibleNonradialStateEntropy S eps (periodicHeightOperator H P (compatibleNonradialExactWeakQES S))

theorem actual_compatible_nonradial_physical_entropy_limit {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (eps : ℝ):
    let H:=compatible_nonradial_flux_graph_physical S
    let P:=compatible_nonradial_flux_graph_periodic S
    let u:=compatibleNonradialExactWeakQES S
    Tendsto (compatibleNonradialPhysicalRegulatedEntropy S eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+actualExactWeakGeneralizedEntropy H P (compatibleNonradialStateEntropy S eps) u eps)) := by
  dsimp only
  let h:=compatibleNonradialFluxGraph a J K
  let H:=compatible_nonradial_flux_graph_physical S
  let P:=compatible_nonradial_flux_graph_periodic S
  let u:=compatibleNonradialExactWeakQES S
  obtain ⟨C,C0,B⟩:=physical_graph_uniform_half_trace_of_cubic H
  have L:=actual_nonradial_three_halves_physical_finite_part H.measuredHeight
    (actual_uniform_half_log_radius_trace C0 B) H.finiteQuad
  rw [←weak_physical_area_agrees_actual H] at L
  have E:=(L.div_const eps).add_const (compatibleNonradialStateEntropy S eps (periodicHeightOperator H P u))
  have Z:(-2*π+weakPhysicalAreaDefect (diskEnergyVector H))/eps+
      compatibleNonradialStateEntropy S eps (periodicHeightOperator H P u)=
      -2*π/eps+actualExactWeakGeneralizedEntropy H P (compatibleNonradialStateEntropy S eps) u eps:=by
    unfold actualExactWeakGeneralizedEntropy
    change _= -2*π/eps+ (weakPhysicalAreaDefect (diskEnergyVector H)/eps+
      compatibleNonradialStateEntropy S eps (periodicHeightOperator H P u))
    ring
  rw [Z] at E
  apply E.congr
  intro p
  unfold compatibleNonradialPhysicalRegulatedEntropy
  ring

theorem actual_compatible_nonradial_direct_cutoff_minimum {a b eps : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (E : 0<eps)
    (v : periodicPhysicalClosure (compatible_nonradial_flux_graph_physical S) (compatible_nonradial_flux_graph_periodic S))
    {g : ℝ×ℝ→ℝ} (M : Measurable g)
    (G : g=ᵐ[diskMeasure] (periodicHeightOperator (compatible_nonradial_flux_graph_physical S)
      (compatible_nonradial_flux_graph_periodic S) v:DiskGradientL2))
    {C : ℝ} (C0 : 0≤C) (B : ∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤C*t*sqrt t):
    let H:=compatible_nonradial_flux_graph_physical S
    let P:=compatible_nonradial_flux_graph_periodic S
    let u:=compatibleNonradialExactWeakQES S
    let a0:=-2*π/eps+actualExactWeakGeneralizedEntropy H P (compatibleNonradialStateEntropy S eps) u eps
    let b0:=-2*π/eps+actualExactWeakGeneralizedEntropy H P (compatibleNonradialStateEntropy S eps) v eps
    Tendsto (compatibleNonradialPhysicalRegulatedEntropy S eps) (𝓝[>] (0:ℝ)) (𝓝 a0) ∧
      Tendsto (fun p=>exactStateDirectRegulatedEntropy H P (compatibleNonradialStateEntropy S eps) v g eps p)
        (𝓝[>] (0:ℝ)) (𝓝 b0) ∧ a0≤b0 := by
  dsimp only
  refine ⟨actual_compatible_nonradial_physical_entropy_limit S eps,
    actual_exact_weak_state_direct_cutoff_limit _ _ _ v M C0 B eps,?_⟩
  exact add_le_add (le_refl _) (actual_compatible_nonradial_qes_global_minimum S E v)

theorem actual_compatible_nonradial_scaled_slope_bound {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K):
    let u:=diskEnergyVector (compatible_nonradial_flux_graph_physical S)
    ∀ᵐx ∂diskMeasure,x.1^2*((u 0 x)^2+(u 1 x)^2)≤1 := by
  dsimp only
  let h:=compatibleNonradialFluxGraph a J K
  let H:=compatible_nonradial_flux_graph_physical S
  let u:=diskEnergyVector H
  have R:((u 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR h:=(physical_weighted_R_memLp H).coeFn_toLp
  have A:((u 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA h:=(physical_weighted_A_memLp H).coeFn_toLp
  filter_upwards [R,A,ae_actual_depth] with x R0 A0 X
  change x.1^2*((u 0 x)^2+(u 1 x)^2)≤1
  rw [R0,A0]
  unfold physicalWeightedR physicalWeightedA
  rw [mul_pow,mul_pow,sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le),
    sq_sqrt (show 0≤angularWeight x.1 from (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le)]
  have R1:measuredGraphR h x=inverseFluxRadialField J K x.1 x.2:=
    (compact_compatible_graph_radial_derivative S.slopes x.1 x.2).deriv
  have A1:measuredGraphA h x=inverseFluxAngularField J K x.1 x.2:=
    (compact_compatible_graph_angular_derivative S.slopes x.1 x.2).deriv
  rw [R1,A1]
  exact (exact_nonradial_inverse_scaled_slope_half_saturation X (S.halfSaturation x.1 X x.2)).2

theorem actual_compatible_nonradial_area_hessian_elliptic {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (v : DiskEnergyHilbert):
    ‖v‖^2/3≤actualWeakAreaSecondVariation (diskEnergyVector (compatible_nonradial_flux_graph_physical S)) v :=
  actual_weak_area_local_hessian_ellipticity v (actual_compatible_nonradial_scaled_slope_bound S)

#print axioms actual_compatible_nonradial_direct_cutoff_minimum
#print axioms actual_compatible_nonradial_area_hessian_elliptic
end AdS4CFT3.DiskQES.Angular
