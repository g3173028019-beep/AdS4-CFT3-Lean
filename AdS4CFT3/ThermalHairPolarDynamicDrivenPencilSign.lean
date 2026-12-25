import AdS4CFT3.ThermalHairPolarDynamicOffaxisPencil

/-!
# Signed imaginary response of a nonzero driven physical pencil

For a nonreal spectral parameter, a nontrivial mode
with vanishing incoming imaginary energy has a strictly
signed outgoing imaginary boundary energy. This conclusion
uses only the positive spectral and inverse-kinetic Gram
matrices; no assumption on the sign of the reference
potential is needed. It is the radial self-adjoint origin
of the Weyl/Herglotz property.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

theorem driven_pencil_boundary_sign {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight}
    {q:ℂ} {u:ℝ→Canonical} {J:ℝ} (H:PencilPath R A K q u) (qn:q.im≠0)
    (positive:∀r>R,0<(K r).a ∧ 0<(K r).b-(K r).c^2/(K r).a)
    (kinetic:∀r>R,0<(A r).k11 ∧ 0<(A r).k22-(A r).k12^2/(A r).k11)
    (ir:Tendsto (fun r=>imaginaryEnergy (u r)) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (fun r=>imaginaryEnergy (u r)) atTop (𝓝 J))
    (nonzero:∃r>R,¬((u r).x=0∧(u r).y=0∧(u r).p=0∧(u r).q=0)):
    0<q.im*J:=by
  let F:=fun r=>q.im*imaginaryEnergy (u r)
  have I:Tendsto F (𝓝[>]R) (𝓝 0):=by simpa [F] using ir.const_mul q.im
  have U:Tendsto F atTop (𝓝 (q.im*J)):=uv.const_mul q.im
  have D(r:ℝ)(hr:R<r):HasDerivAt F
      (q.im^2*quadratic (K r).a (K r).c (K r).b (u r).x (u r).y) r:=by
    convert (pencil_imaginary_energy_jet H hr).const_mul q.im using 1 <;> ring
  have mono:MonotoneOn F (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) (fun r h=>(D r h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ioi] at h;exact (D r h).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Ioi] at h;rw [(D r h).deriv]
      exact mul_nonneg (sq_nonneg _) (real_quadratic_strict (positive r h).1 (positive r h).2 _ _).1
  have bound(r:ℝ)(hr:R<r):0≤F r ∧ F r≤q.im*J:=by
    constructor
    · apply le_of_tendsto I
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      exact mono ht.1 hr ht.2.le
    · apply ge_of_tendsto U
      filter_upwards [eventually_gt_atTop r] with t ht
      exact mono hr (hr.trans ht) ht.le
  have nonneg:0≤q.im*J:=(bound (R+1) (lt_add_one R)).1.trans (bound (R+1) (lt_add_one R)).2
  by_contra! bad
  have eq:q.im*J=0:=le_antisymm bad nonneg
  have J0:J=0:=(mul_eq_zero.mp eq).resolve_left qn
  have uv0:Tendsto (fun r=>imaginaryEnergy (u r)) atTop (𝓝 0):=J0 ▸ uv
  obtain ⟨r,hr,h⟩:=nonzero
  exact h (pencil_offaxis_exclusion H qn positive kinetic ir uv0 r hr)

/-- With α=1 and real coupling γ>0, the physical BF flux
J=−2γ Im β implies a Weyl response whose imaginary part
has the opposite sign to the imaginary part of z in the
growing half-plane. -/
theorem driven_weyl_imaginary_sign {g:ℝ} {z beta:ℂ}
    (g0:0<g) (zr:0<z.re) (h:0<(z^2).im*(-2*g*beta.im)):
    z.im*beta.im<0:=by
  rw [pow_two,Complex.mul_im] at h
  have e:(z.re*z.im+z.im*z.re)*(-2*g*beta.im)=
      (4*g*z.re)*(-(z.im*beta.im)):=by ring
  rw [e] at h
  have pos:0<4*g*z.re:=by positivity
  have H:=pos_of_mul_pos_right h pos.le
  exact neg_pos.mp H

#print axioms driven_pencil_boundary_sign
#print axioms driven_weyl_imaginary_sign
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
