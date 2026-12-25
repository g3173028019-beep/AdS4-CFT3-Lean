import AdS4CFT3.ThermalHairPolarDynamicRealPencilEnergy

/-!
# High real growth: driven shifted energy has nonnegative UV limit

The old high-growth homogeneous exclusion uses two
zero endpoint fluxes. Retaining the actual nonzero
driven UV limit, the same physical positive spectral
weight and shifted-potential lower bound force it to
be nonnegative. This is the exact spectral energy
inequality needed to control the physical normalized
Robin susceptibility at high real growth.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex Set Filter
open scoped Topology

theorem driven_high_growth_boundary_nonnegative {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight} {q c e:ℝ}
    {u:ℝ→Canonical} (H:PencilPath R A K q u) (g:c<q)
    {S:ℝ→SymShift} (D:ShiftSmooth R S)
    (positive:∀r>R,0<(K r).a ∧ 0<(K r).b-(K r).c^2/(K r).a)
    (kinetic:∀r>R,0<(A r).k11 ∧ 0<(A r).k22-(A r).k12^2/(A r).k11)
    (L:∀r>R,∀X W,potentialEnergy (fullShiftBlocks (A r) (S r) (shiftDerivative S r)) X W≥
      -c*weightEnergy (K r) X W)
    (ir:Tendsto (fun r=>pairEnergy (fullShift (S r) (u r))) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (fun r=>pairEnergy (fullShift (S r) (u r))) atTop (𝓝 e)):0≤e:=by
  let A₁:=fun r=>fullShiftBlocks (addSpectralWeight (A r) (K r) q) (S r) (shiftDerivative S r)
  let v:=fun r=>fullShift (S r) (u r)
  have P:BlockPath R A₁ v:=full_shift_path (real_pencil_path H) D
  have V(r:ℝ)(hr:R<r)(X W:ℂ):0≤potentialEnergy (A₁ r) X W:=by
    dsimp only [A₁]
    rw [shift_commutes_spectral_weight]
    exact (high_growth_positive_quadratic _ _ g (positive r hr).1 (positive r hr).2 (L r hr) X W).1
  let F:=fun r=>pairEnergy (v r)
  have J(r:ℝ)(hr:R<r):HasDerivAt F
      (quadratic (A₁ r).k11 (A₁ r).k12 (A₁ r).k22 (v r).p (v r).q+
        potentialEnergy (A₁ r) (v r).x (v r).y) r:=block_energy_jet P hr
  have K0(r:ℝ)(hr:R<r):0≤quadratic (A₁ r).k11 (A₁ r).k12 (A₁ r).k22 (v r).p (v r).q:=
    (real_quadratic_strict (kinetic r hr).1 (kinetic r hr).2 _ _).1
  have mono:MonotoneOn F (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) (fun r h=>(J r h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ioi] at h;exact (J r h).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Ioi] at h;rw [(J r h).deriv]
      exact add_nonneg (K0 r h) (V r h _ _)
  have nonnegative(r:ℝ)(hr:R<r):0≤F r:=by
    apply le_of_tendsto ir
    filter_upwards [Ioo_mem_nhdsGT hr] with t h
    exact mono h.1 hr h.2.le
  apply ge_of_tendsto uv
  filter_upwards [eventually_gt_atTop R] with r hr
  exact nonnegative r hr

#print axioms driven_high_growth_boundary_nonnegative
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
