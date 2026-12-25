import AdS4CFT3.HydroElectricRNDyonicTensorCompactUVControl
/-!
# Real-axis-uniform sources and finite radial stress anchors

The global closed-half-plane envelope also bounds the asymptotic strain
and each finite-cutoff momentum on a frequency-bounded causal set.
In particular one need not invoke interior holomorphy/compactness to
bound the initial data in the renormalized UV argument. These estimates
support the actual limiting-absorption question, which is stronger than
holomorphy strictly above the real axis.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open UV

theorem closed_source_cap {h n b R:ℝ} (hp:0<h) (hot:0<temperature h n b)
    {z:ℂ} (causal:z.re≤0) (size:‖z‖≤R):‖infinitySource hp hot z‖≤globalCap h n b R:=by
  obtain ⟨E,_,_,L⟩:=incoming_spec hp hot causal
  apply le_of_tendsto L.norm
  exact (eventually_ge_atTop h).mono (fun _ hr=>compact_bound hp hot causal E size hr)

theorem closed_cutoff_anchor {h n b R:ℝ} (hp:0<h) (hot:0<temperature h n b) (r0:0≤R):
    ∀ᶠr:ℝ in atTop,∃C:ℝ,0≤C ∧∀z:ℂ,z.re≤0→‖z‖≤R→
      ‖J h n b z (subtracted z (infinitySource hp hot z) (incoming hp hot z)) r‖≤C:=by
  let A:=Real.exp (2*R);let B:=globalCap h n b R
  have a:0≤A:=(Real.exp_pos _).le;have b0:0≤B:=(Real.exp_pos _).le
  filter_upwards [eventually_gt_atTop h,compact_weight h n b R r0] with r hr W
  let N:=|black h n b r|
  let U:=2/coercivity h n b*R*B/r^2
  have rp:=hp.trans hr
  have c:0≤2/coercivity h n b:=div_nonneg (by norm_num) (coercive hp hot).le
  have u:0≤U:=div_nonneg (mul_nonneg (mul_nonneg c r0) b0) (sq_nonneg _)
  have n0:0≤N:=abs_nonneg _
  refine ⟨A*r^2*N*U+R*B*(A*N),by positivity,?_⟩
  intro z side size;obtain ⟨E,_,S,_⟩:=incoming_spec hp hot side
  have w:‖weight h n b z r‖≤A:=(W z size).1
  have cap:=closed_source_cap hp hot side size
  have d:‖deriv (incoming hp hot z) r‖≤U:=(global_slope_control hp hot side E hr b0
    (fun t T=>compact_bound hp hot side E size T.1)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size c) b0) (sq_nonneg _))
  rw [dressed_at (infinitySource hp hot z) hp S hr]
  apply (norm_sub_le _ _).trans
  unfold J
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  change _≤A*r^2*N*U+R*B*(A*N)
  apply add_le_add
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w (sq_nonneg _)) n0) d (norm_nonneg _) (by positivity)
  · exact mul_le_mul (mul_le_mul size cap (norm_nonneg _) r0) (mul_le_mul_of_nonneg_right w n0) (by positivity) (mul_nonneg r0 b0)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
