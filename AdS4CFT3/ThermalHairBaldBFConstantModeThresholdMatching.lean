import AdS4CFT3.ThermalHairBaldBFNonnegativeStaticSeriesPhysical
import AdS4CFT3.ThermalHairBaldBFPositiveAngularPhysicalReferenceGap

/-! # Identify the original constant-mode series threshold with the true marginal reference

The nonnegative-angular series at λ=0 is now a genuine
regular physical static Weyl pair, with its exact BF
coefficients. Compare it to the actual homogeneous marginal
reference whose genuine strong BF finite/log ratio is
3log2+log μ. These solve the identical radial Weyl problem;
their Wronskian has zero derivative and zero horizon limit,
so their finite/logarithmic coefficient ratio is identical.
This closes the reference normalization at the physical
constant harmonic, not merely a numerical special-function
identity or an extrapolation from λ>0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Real
open scoped Topology

theorem constant_reference_series_static_wronskian_zero
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux):
    ∀r>1,RealWeyl.wronskian (constantReferenceField red) (constantReferenceMomentum flux)
      (field 0 0) (momentum 0 0) r=0:=by
  let W:=RealWeyl.wronskian (constantReferenceField red) (constantReferenceMomentum flux)
      (field 0 0) (momentum 0 0)
  have E:=actual_constant_reference_weyl_mode A
  have F:=actual_nonnegative_static_angular_scalar_mode (lam:=0) le_rfl
  have d (r:ℝ) (hr:1<r):HasDerivAt W 0 r:=by
    have J:=RealWeyl.exact_weyl_jet E F hr
    simpa [W] using J
  have H:Tendsto W (𝓝[>](1:ℝ)) (𝓝 0):=by
    obtain ⟨U,P⟩:=actual_constant_reference_horizon_readouts A
    obtain ⟨V,Q⟩:=actual_nonnegative_static_angular_horizon (lam:=0) le_rfl
    change Tendsto (fun r=>constantReferenceField red r*momentum 0 0 r-constantReferenceMomentum flux r*field 0 0 r) (𝓝[>] (1:ℝ)) (𝓝 0)
    simpa only [mul_zero,zero_mul,sub_zero] using (U.mul Q).sub (P.mul V)
  have mon:MonotoneOn W (Ioi (1:ℝ)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 1)
      (fun r hr=>(d r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (d r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(d r hr).deriv]
  have anti:AntitoneOn W (Ioi (1:ℝ)):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 1)
      (fun r hr=>(d r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (d r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(d r hr).deriv]
  intro r hr
  have h:∀ᶠ t in 𝓝[>](1:ℝ),t∈Ioo (1:ℝ) r:=Ioo_mem_nhdsGT hr
  exact le_antisymm (ge_of_tendsto H (h.mono fun t ht=>anti ht.1 hr ht.2.le))
    (le_of_tendsto H (h.mono fun t ht=>mon ht.1 hr ht.2.le))

theorem actual_constant_series_threshold_matches_reference
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux) {μ:ℝ} (mp:0<μ):
    β 0 0 μ/α 0 0=3*Real.log 2+Real.log μ:=by
  have p:=physical_nonnegative_angular_params (lam:=0) (z:=0) le_rfl le_rfl
  have ap:0<α 0 0:=mul_pos (by norm_num) (logCoefficient_positive p.1 p.2)
  have E:=actual_constant_reference_physical_BF A mp
  have F:=actual_nonnegative_static_angular_BF_trace (lam:=0) le_rfl mp
  have W:=E.weyl_limit (constant_reference_log_limit mp) F
  have Z:Tendsto (RealWeyl.wronskian (constantReferenceField red) (constantReferenceMomentum flux)
      (field 0 0) (momentum 0 0)) atTop (𝓝 0):=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (1:ℝ)).mono fun r hr=>(constant_reference_series_static_wronskian_zero A r hr).symm)
  have eq:=tendsto_nhds_unique W Z
  apply (div_eq_iff ap.ne').mpr
  linarith

theorem actual_constant_series_finite_ratio_matches_reference
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux):
    finiteCoefficient 1 (3/16)/(2*logCoefficient 1 (3/16))=3*Real.log 2:=by
  have E:=actual_constant_series_threshold_matches_reference A (μ:=1) zero_lt_one
  have q:productPar 0 0=(3/16:ℝ):=by norm_num [productPar]
  simpa [β,α,cpar,q] using E

#print axioms actual_constant_series_threshold_matches_reference
#print axioms actual_constant_series_finite_ratio_matches_reference
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
