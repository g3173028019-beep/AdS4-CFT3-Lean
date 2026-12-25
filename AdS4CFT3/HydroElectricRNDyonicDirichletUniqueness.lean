import AdS4CFT3.HydroElectricRNDyonicEFBoundarySolution
/-!
# Uniqueness of the regular finite-field stationary Dirichlet response

Away from the simple horizon, the two solutions of the same first-order
metric equation can differ by a multiple of f. The non-normalizable
UV shift fixes that multiple to zero. The photon then differs by a
constant gauge translation, also fixed by its UV source. This statement
does not demand any extra spectral assumption.
-/
noncomputable section
set_option maxHeartbeats 335000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Flow Stationary Membrane
namespace Uniqueness

theorem from_upper {a L:ℝ} (ha:a≤L) {F:ℝ→ℂ} (d:∀x∈Icc a L,HasDerivAt F 0 x):
    F a=F L:=by
  have t:=constant_of_has_deriv_right_zero (show ContinuousOn F (Icc a L) from
    fun x hx=>(d x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(d x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) L ⟨ha,le_rfl⟩
  exact t.symm

/-- Uniqueness inside the open exterior, including the conformal
boundary. This argument does not divide by the horizon lapse itself. -/
theorem metric_exterior {L:ℝ} {f k a:ℝ→ℂ} (kf:k L=a L)
    (smooth:∀u∈Ioc 0 L,DifferentiableAt ℝ f u ∧ DifferentiableAt ℝ k u ∧ DifferentiableAt ℝ a u)
    (nz:∀u∈Ioc 0 L,f u≠0)
    (eq:∀u∈Ioc 0 L,f u*deriv k u-deriv f u*k u=f u*deriv a u-deriv f u*a u) {u:ℝ}
    (hu:u∈Ioc 0 L):k u=a u:=by
  let F:=fun y=>(k y-a y)/f y
  have d (y:ℝ) (hy:y∈Icc u L):HasDerivAt F 0 y:=by
    have H:y∈Ioc 0 L:=⟨hu.1.trans_le hy.1,hy.2⟩
    obtain ⟨df,dk,da⟩:=smooth y H
    apply ((dk.hasDerivAt.fun_sub da.hasDerivAt).fun_div df.hasDerivAt (nz y H)).congr_deriv
    field_simp [nz y H];linear_combination (norm:=ring) eq y H
  have e:=from_upper hu.2 d
  have z:F L=0:=by simp [F,kf]
  rw [z] at e
  rcases div_eq_zero_iff.mp e with v|v
  · exact sub_eq_zero.mp v
  · exact (nz u hu v).elim

theorem equal_to_tip {L:ℝ} (hp:0<L) {f g:ℝ→ℂ} (c:ContinuousAt f 0) (d:ContinuousAt g 0)
    (eq:EqOn f g (Ioc 0 L)):f 0=g 0:=by
  have seq:f=ᶠ[𝓝[>] (0:ℝ)] g:=by
    have ub:Iio L∈𝓝[>] (0:ℝ):=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)
    filter_upwards [self_mem_nhdsWithin,ub] with u pu ub
    exact eq ⟨pu,(show u<L from ub).le⟩
  exact tendsto_nhds_unique (c.continuousWithinAt (s:=Ioi 0)) ((d.continuousWithinAt (s:=Ioi 0)).congr' seq.symm)

theorem photon_whole {L:ℝ} {g a:ℝ→ℂ} (kf:g L=a L)
    (D:∀u∈Icc 0 L,HasDerivAt g (deriv a u) u ∧ DifferentiableAt ℝ a u):
    EqOn g a (Icc 0 L):=by
  intro u hu
  have t:=from_upper (F:=fun u=>g u-a u) hu.2 (fun x hx=>by
    have H:=D x ⟨hu.1.trans hx.1,hx.2⟩
    simpa only [sub_self] using H.1.fun_sub H.2.hasDerivAt)
  simpa only [kf,sub_self,sub_eq_zero] using t

theorem metric_no_extra_mode {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (E Z v:ℂ)
    (bal:balanced (entropy h) (temperature h n b) n b E Z v) (k:ℝ→ℂ)
    (kd:∀u∈Icc 0 h⁻¹,DifferentiableAt ℝ k u) (uv:k h⁻¹=0)
    (ode:∀u∈Ioc 0 h⁻¹,(f h n b u:ℂ)*deriv k u-deriv (fun w=>(f h n b w:ℂ)) u*k u=
      forcing h n b v (ohm n b E v) E Z u):
    EqOn k (EF.metric h n b v (ohm n b E v) E Z) (Icc 0 h⁻¹):=by
  let j:=ohm n b E v
  have ends:=EF.metric_boundary hp hot v j E Z
  have d:=fun (u:ℝ) (hu:u∈Icc 0 h⁻¹)=>EF.metric_smooth hp hot v j E Z hu
  have f' (u:ℝ):DifferentiableAt ℝ (fun w=>(f h n b w:ℂ)) u:=
    (((hasDerivAt_id' u).fun_mul (derivative_ell h n b u)).ofReal_comp).differentiableAt
  have inside:EqOn k (EF.metric h n b v j E Z) (Ioc 0 h⁻¹):=fun u hu=>
    metric_exterior (f:=fun w=>(f h n b w:ℂ)) (uv.trans ends.2.symm)
      (fun w hw=>⟨f' w,kd w ⟨hw.1.le,hw.2⟩,d w ⟨hw.1.le,hw.2⟩⟩)
      (fun w hw=>Complex.ofReal_ne_zero.mpr (mul_pos hw.1 (ell_pos hp hot ⟨hw.1.le,hw.2⟩)).ne')
      (fun w hw=>(ode w hw).trans (EF.metric_ode hp hot E Z v bal ⟨hw.1.le,hw.2⟩).symm) hu
  intro u hu;rcases eq_or_lt_of_le hu.1 with h0|hplus
  · subst u
    exact equal_to_tip (inv_pos.mpr hp) (kd 0 hu).continuousAt (d 0 hu).continuousAt inside
  · exact inside ⟨hplus,hu.2⟩

end Uniqueness
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
