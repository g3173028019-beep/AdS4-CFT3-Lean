import Mathlib

/-!
# The actual nonextremal optical clock diverges negatively

The physical radial optical equation is τ′=1/s. A
positive simple horizon speed s(r)/(r−R)→k>0 implies
τ(r)→−∞ by comparison with a logarithm; no expansion
of the tortoise coordinate or free clock boundary
value is assumed. This supplies the genuine phase
decay for all complex positive growth exponents and
the actual globally normalized advanced seeds.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter
open scoped Topology

theorem optical_clock_atBot_of_speed_bound {R a K:ℝ} {s τ:ℝ→ℝ}
    (ra:R<a) (Kp:0<K)
    (speed:∀r∈Ioo R a,0<s r∧s r≤K*(r-R))
    (clock:∀r>R,HasDerivAt τ (1/s r) r):
    Tendsto τ (𝓝[>]R) atBot:=by
  let c:=K⁻¹
  let b:ℝ:=(R+a)/2
  have Rb:R<b:=by dsimp [b];linarith
  have ba:b<a:=by dsimp [b];linarith
  let F:=fun r=>τ r-c*Real.log (r-R)
  have J(r:ℝ)(h:r∈Ioo R a):HasDerivAt F (1/s r-c*(r-R)⁻¹) r:=by
    have L:=((hasDerivAt_id' r).sub_const R).log (sub_ne_zero.mpr h.1.ne')
    simpa only [F,one_div,div_eq_mul_inv,one_mul] using (clock r h.1).fun_sub (L.const_mul c)
  have M:MonotoneOn F (Ioo R a):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo R a)
    · intro r h;exact (J r h).continuousAt.continuousWithinAt
    · intro r h;rw [interior_Ioo] at h;exact (J r h).differentiableAt.differentiableWithinAt
    · intro r h
      rw [interior_Ioo] at h
      rw [(J r h).deriv,sub_nonneg]
      have p:0<r-R:=sub_pos.mpr h.1
      have E:= (inv_le_inv₀ (by positivity : 0<K*(r-R)) (speed r h).1).mpr (speed r h).2
      simpa only [c,mul_inv_rev,mul_comm,one_div] using E
  have bound:∀ᶠ r in 𝓝[>]R,τ r≤F b+c*Real.log (r-R):=by
    filter_upwards [Ioo_mem_nhdsGT Rb] with r h
    have rel:=M ⟨h.1,h.2.trans ba⟩ ⟨Rb,ba⟩ h.2.le
    dsimp [F] at rel
    linarith
  have shift:Tendsto (fun r:ℝ=>r-R) (𝓝[>]R) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    have C:Continuous (fun r:ℝ=>r-R):=continuous_id.sub continuous_const
    have L:Tendsto (fun r:ℝ=>r-R) (𝓝 R) (𝓝 0):=by simpa only [sub_self] using C.tendsto R
    refine ⟨L.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r h
    change R<r at h
    exact sub_pos.mpr h
  have log:=Real.tendsto_log_nhdsGT_zero.comp shift
  have L:Tendsto (fun r=>F b+c*Real.log (r-R)) (𝓝[>]R) atBot:=
    tendsto_atBot_add_const_left _ _ ((tendsto_const_mul_atBot_of_pos (inv_pos.mpr Kp)).2 log)
  exact tendsto_atBot_mono' _ bound L

theorem true_nonextremal_optical_clock_atBot {R k:ℝ} {s τ:ℝ→ℝ}
    (kp:0<k) (speed:∀r>R,0<s r)
    (simple:Tendsto (fun r=>s r/(r-R)) (𝓝[>]R) (𝓝 k))
    (clock:∀r>R,HasDerivAt τ (1/s r) r):
    Tendsto τ (𝓝[>]R) atBot:=by
  have K:0<2*k:=by linarith
  have ev:∀ᶠ r in 𝓝[>]R,s r/(r-R)<2*k:=simple.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨a,ra,inc⟩:=(nhdsGT_basis R).mem_iff.mp ev
  apply optical_clock_atBot_of_speed_bound ra K _ clock
  intro r hr
  exact ⟨speed r hr.1,((div_lt_iff₀ (sub_pos.mpr hr.1)).mp (inc hr)).le⟩

#print axioms true_nonextremal_optical_clock_atBot
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
