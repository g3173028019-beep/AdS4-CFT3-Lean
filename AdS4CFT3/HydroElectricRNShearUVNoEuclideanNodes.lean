import AdS4CFT3.HydroElectricRNShearUVHorizonPower
/-!
# No node or normalization pole on the positive Euclidean axis

For the real part of the horizon-normalized static Einstein shear
wave, the outward energy flux W·P has a nonnegative derivative.
The actual Jost horizon asymptotics make it strictly positive already
just outside the horizon. Thus the physical solution can always be
normalized to unit Dirichlet data, without supposing a nonzero source.
-/
noncomputable section
set_option maxHeartbeats 335000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

def waveD {a:ℝ} (hot:a<3) (k r:ℝ):ℝ:=waveP hot k r/(r^2*speed a r)
def wavePD {a:ℝ} (hot:a<3) (k r:ℝ):ℝ:=k^2*r^2*wave hot k r/speed a r

theorem real_radial_system {a k r:ℝ} (hot:a<3) (kp:0<k) (hr:1<r):
    HasDerivAt (wave hot k) (waveD hot k r) r ∧ HasDerivAt (waveP hot k) (wavePD hot k r) r:=by
  have C:=complex_wave hot kp
  have A:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (C.field r hr).hasDerivAt
  have P:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (C.kg r hr)
  have up:=speed_positive hot hr
  have rp:0<r:=zero_lt_one.trans hr
  refine ⟨A.congr_deriv ?_,P.congr_deriv ?_⟩
  · unfold waveD waveP Jost.momentum Jost.principal
    simp only [Complex.re_ofReal_mul,Complex.reCLM_apply]
    field_simp [up.ne',rp.ne'] <;>ring
  · unfold wavePD wave Jost.density
    simp only [Complex.ofReal_zero,zero_add,←Complex.ofReal_pow,←Complex.ofReal_mul,
      Complex.re_ofReal_mul,Complex.reCLM_apply]
    ring

theorem outward_energy_derivative {a k r:ℝ} (hot:a<3) (kp:0<k) (hr:1<r):
    HasDerivAt (fun t=>wave hot k t*waveP hot k t)
      ((waveP hot k r)^2/(r^2*speed a r)+k^2*r^2*(wave hot k r)^2/speed a r) r:=by
  obtain ⟨H,P⟩:=real_radial_system hot kp hr
  apply (H.fun_mul P).congr_deriv;unfold waveD wavePD;ring

theorem outward_energy_increases {a k:ℝ} (hot:a<3) (kp:0<k):
    MonotoneOn (fun r=>wave hot k r*waveP hot k r) (Ioi 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun _ h=>(outward_energy_derivative hot kp h).continuousAt.continuousWithinAt
  · exact fun _ h=>(outward_energy_derivative hot kp (interior_subset h)).differentiableAt.differentiableWithinAt
  · intro r h;have hr:1<r:=interior_subset h
    rw [(outward_energy_derivative hot kp hr).deriv]
    have f:=speed_positive hot hr;positivity

theorem no_nodes {a k r:ℝ} (hot:a<3) (kp:0<k) (hr:1<r):
    0<wave hot k r*waveP hot k r ∧ wave hot k r≠0 ∧ waveP hot k r≠0:=by
  have E:=normalized_ingoing hot kp
  have Y:Tendsto (realEF hot k) (𝓝[>](1:ℝ)) (𝓝 1):=by
    change Tendsto (fun r=>(actualEF hot k r).re) (𝓝[>](1:ℝ)) _
    simpa only [Function.comp_def,Complex.one_re] using Complex.continuous_re.continuousAt.tendsto.comp E.1
  have J:=momentum_ratio_limit hot kp
  have G:∀ᶠ x in 𝓝[>](1:ℝ),0<wave hot k x*waveP hot k x:=by
    filter_upwards [Y.eventually_const_lt zero_lt_one,J.eventually_const_lt kp] with x h p
    have d:0<dampingFactor a k x:=Real.exp_pos _
    have q:0<waveP hot k x:=(div_pos_iff_of_pos_right d).mp p
    rw [actual_amplitude];exact mul_pos (mul_pos d h) q
  obtain ⟨u,A,h⟩:=(G.and (Ioo_mem_nhdsGT hr)).exists
  have T:=A.trans_le (outward_energy_increases hot kp h.1 hr h.2.le)
  have nz:=mul_ne_zero_iff.mp T.ne'
  exact ⟨T,nz.1,nz.2⟩

theorem strongly_regular_horizon {a k:ℝ} (hot:a<3) (high:3-a<k):
    Tendsto (wave hot k) (𝓝[>](1:ℝ)) (𝓝 0) ∧
    Tendsto (waveP hot k) (𝓝[>](1:ℝ)) (𝓝 0) ∧
    Tendsto (waveD hot k) (𝓝[>](1:ℝ)) (𝓝 0) ∧
    Tendsto (wavePD hot k) (𝓝[>](1:ℝ)) (𝓝 0) :=by
  have kp:0<k:=(sub_pos.mpr hot).trans high
  have X:Tendsto (fun r:ℝ=>r) (𝓝[>]1) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have D:=factor_limit hot kp;have S:=factor_over_speed hot high
  have L:=momentum_ratio_limit hot kp
  have E:Tendsto (realEF hot k) (𝓝[>](1:ℝ)) (𝓝 1):=by
    change Tendsto (fun r=>(actualEF hot k r).re) (𝓝[>](1:ℝ)) _
    simpa only [Function.comp_def,Complex.one_re] using Complex.continuous_re.continuousAt.tendsto.comp (normalized_ingoing hot kp).1
  have y:=D.mul E;rw [zero_mul] at y
  have p:=L.mul D;rw [mul_zero] at p
  have v:=(L.mul S).div (X.pow 2) (by norm_num)
  have q:=(((X.pow 2).const_mul (k^2)).mul E).mul S
  simp only [mul_zero,zero_div] at v q
  refine ⟨y.congr' (.of_forall (fun _=>(actual_amplitude hot).symm)),p.congr' ?_,v.congr' ?_,q.congr' ?_⟩
  · filter_upwards with r;exact div_mul_cancel₀ _ (Real.exp_pos _).ne'
  · filter_upwards [self_mem_nhdsWithin] with r h
    have hr:1<r:=h;unfold waveD
    change waveP hot k r/dampingFactor a k r*(dampingFactor a k r/speed a r)/r^2=_
    have non:dampingFactor a k r≠0:=(Real.exp_pos _).ne'
    field_simp [non,(speed_positive hot hr).ne',(zero_lt_one.trans hr).ne'] <;>ring_nf <;>simp [mul_assoc,non]
  · filter_upwards with r
    change k^2*r^2*realEF hot k r*(dampingFactor a k r/speed a r)=wavePD hot k r
    unfold wavePD;rw [actual_amplitude];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
