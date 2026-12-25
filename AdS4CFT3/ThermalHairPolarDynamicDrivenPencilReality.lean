import AdS4CFT3.ThermalHairPolarDynamicDrivenPencilSign

/-!
# True real-frequency response is real

The imaginary canonical energy is conserved when the
real Hamiltonian pencil has a real spectral parameter.
The incoming zero imaginary flux and outgoing BF
coefficient then force the normalized scalar response
to be real, without a separate reality assumption on
a particular complex representative of the mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

theorem driven_real_pencil_boundary_zero {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight}
    {q:ℂ} {u:ℝ→Canonical} {J:ℝ} (H:PencilPath R A K q u) (qn:q.im=0)
    (ir:Tendsto (fun r=>imaginaryEnergy (u r)) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (fun r=>imaginaryEnergy (u r)) atTop (𝓝 J)):
    J=0:=by
  let F:=fun r=>imaginaryEnergy (u r)
  have D(r:ℝ)(hr:R<r):HasDerivAt F 0 r:=by
    simpa only [F,qn,zero_mul] using pencil_imaginary_energy_jet H hr
  have C:ContinuousOn F (Ioi R):=fun r hr=>(D r hr).continuousAt.continuousWithinAt
  have Diff:DifferentiableOn ℝ F (interior (Ioi R)):=by
    intro r hr
    rw [interior_Ioi] at hr
    exact (D r hr).differentiableAt.differentiableWithinAt
  have le:AntitoneOn F (Ioi R):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi R) C Diff
    intro r hr;rw [interior_Ioi] at hr
    rw [(D r hr).deriv]
  have ge:MonotoneOn F (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) C Diff
    intro r hr;rw [interior_Ioi] at hr
    rw [(D r hr).deriv]
  have zero(r:ℝ)(hr:R<r):F r=0:=by
    apply le_antisymm
    · apply ge_of_tendsto ir
      filter_upwards [Ioo_mem_nhdsGT hr] with t h
      exact le h.1 hr h.2.le
    · apply le_of_tendsto ir
      filter_upwards [Ioo_mem_nhdsGT hr] with t h
      exact ge h.1 hr h.2.le
  have U:Tendsto F atTop (𝓝 0):=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop R] with r hr;exact (zero r hr).symm)
  exact tendsto_nhds_unique uv U

#print axioms driven_real_pencil_boundary_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
