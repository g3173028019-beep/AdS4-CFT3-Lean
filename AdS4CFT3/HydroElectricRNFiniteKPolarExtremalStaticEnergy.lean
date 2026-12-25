import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticPartner
/-!
# Static extremal Robin coercivity

The true positive polar deformation K²/(K+cu) does not
degenerate at a=3. For arbitrary strong static exterior wave,
vanishing shifted endpoint flux at both ends forces the field
to vanish identically. This works for the decaying IR power
class; bounded ordinary horizon derivative is not imposed.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

theorem ext_static_derivative {K c u:ℝ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:Polar.Wave 3 K c 0 Y D P) (U:u∈Ioo 0 1):
    HasDerivAt (staticFlux 3 K c Y P) (Polar.density 3 K c u 0 (Y u) (D u)) u:=by
  have C:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩
  have n:denom K c u≠0:=(C.1.trans_le C.2).ne'
  have yd:=A.field u U
  apply (dotD yd ((A.equation u U).fun_add ((SD n).ofReal_comp.fun_mul yd))).congr_deriv
  rw [A.momentum u U]
  unfold Polar.density potential Sp S deformation
  simp only [dot,Complex.zero_re,Complex.zero_im,normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.div_re,Complex.div_im,pow_two]
  norm_num
  field_simp [n] <;>ring

lemma ext_static_monotone {K c:ℝ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:Polar.Wave 3 K c 0 Y D P):
    MonotoneOn (staticFlux 3 K c Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (ext_static_derivative K0 rt A U).continuousAt.continuousWithinAt
  · intro u U;exact (ext_static_derivative K0 rt A (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U;rw [interior_Ioo] at U
    rw [(ext_static_derivative K0 rt A U).deriv]
    exact ext_density_nn K0 rt U

theorem ext_static_no_robin {K c:ℝ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:Polar.Wave 3 K c 0 Y D P)
    (UV:Tendsto (staticFlux 3 K c Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (staticFlux 3 K c Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have F:=zero_from_endpoints (ext_static_monotone K0 rt A) UV IR
  intro u U
  have z:HasDerivAt (staticFlux 3 K c Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using F v V
  by_contra e
  exact (ext_density_pos (s:=0) (D:=D u) K0 rt U e).ne'
    ((ext_static_derivative K0 rt A U).unique z)

theorem partner_static_uv_nonzero {K c:ℝ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:FiniteKStability.Wave 3 K c 0 Y D P)
    (UVY:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 (Y 0)))
    (UVP:Tendsto P (𝓝[>](0:ℝ)) (𝓝 (P 0)))
    (IRY:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 0))
    (IRP:Tendsto P (𝓝[<](1:ℝ)) (𝓝 0))
    (src:Y 0≠0):
    partnerP K c Y P 0+((c/K:ℝ):ℂ)*partnerY K c Y P 0≠0:=by
  intro no
  have W:=extremal_static_partner K0 rt A
  have SC:=ext_shift_continuous K0 rt
  have C:ContinuousOn (staticW K c) (Icc 0 1):=by
    intro u U
    have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt U
    exact (staticWD (d.1.trans_le d.2).ne').continuousAt.continuousWithinAt
  have Yc:Tendsto (partnerY K c Y P) (𝓝[>](0:ℝ)) (𝓝 (partnerY K c Y P 0)):=
    ((end_left C).mul UVY).sub UVP
  have Pc:Tendsto (partnerP K c Y P) (𝓝[>](0:ℝ)) (𝓝 (partnerP K c Y P 0)):=
    ((end_left C).mul UVP).sub (((end_left C).pow 2 |>.sub_const ((b K c:ℂ)^2)).mul UVY)
  have S0:=end_left SC
  rw [uv_shift 3 K c K0.ne'] at S0
  have d:Tendsto (fun u=>shiftMomentum 3 K c u (partnerY K c Y P u) (partnerP K c Y P u))
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    have T:=Pc.add (S0.mul Yc)
    rw [no] at T
    exact T
  have UV:Tendsto (staticFlux 3 K c (partnerY K c Y P) (partnerP K c Y P)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    unfold staticFlux
    simpa [dot] using dot_limit Yc d
  have Si:=end_right SC
  have den:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt (show (1:ℝ)∈Icc 0 1 by norm_num)
  rw [tip_shift (den.1.trans_le den.2).ne',ofReal_zero] at Si
  have Yi:Tendsto (partnerY K c Y P) (𝓝[<](1:ℝ)) (𝓝 0):=by
    unfold partnerY
    simpa only [mul_zero,sub_zero] using ((end_right C).mul IRY).sub IRP
  have Ptip:Tendsto (partnerP K c Y P) (𝓝[<](1:ℝ)) (𝓝 0):=by
    unfold partnerP
    simpa only [mul_zero,sub_zero] using ((end_right C).mul IRP).sub
      (((end_right C).pow 2 |>.sub_const ((b K c:ℂ)^2)).mul IRY)
  have IR:Tendsto (staticFlux 3 K c (partnerY K c Y P) (partnerP K c Y P)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    unfold staticFlux shiftMomentum
    have T:=dot_limit Yi (Ptip.add (Si.mul Yi))
    simpa [dot] using T
  have E:=ext_static_no_robin K0 rt W UV IR
  have y:∀u∈Ioo (0:ℝ) 1,Y u=0:=by
    intro u U
    have d:HasDerivAt (partnerY K c Y P) 0 u:=by
      apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using E v V
    have z:=W.momentum u U
    rw [(W.field u U).unique d,mul_zero] at z
    have v:=static_partner_inverse K c Y P u
    rw [E u U,z,mul_zero,zero_add] at v
    exact (mul_eq_zero.mp v.symm).resolve_left (pow_ne_zero 2 (static_b_nonzero K0 rt))
  have T:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (y u U).symm
  exact src (tendsto_nhds_unique UVY T)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
