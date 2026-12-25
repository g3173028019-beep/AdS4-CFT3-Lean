import AdS4CFT3.HydroElectricRNShearUVCompetitors
/-!
# Trial/dual matching costs have exponentially small weight

A demanding Sobolev matching condition across the auxiliary matching
radii would alter the variational domain. Instead both currents and
fields are cut off linearly in the fixed asymptotic slab. The resulting
action estimates below preserve the exact size of the vacuum amplitude
and radial momentum at the outer matching surface.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

theorem slab_weights {a z:ℝ} (an:0≤a) (hot:a<3) (h:z∈Icc b c):
    0<Tensor.black a z ∧ Tensor.black a z≤1 ∧ 1/Tensor.black a z≤2 ∧ 1/z^2≤16 ∧ z^2≤1:=by
  have bp:0<b:=by norm_num [b]
  have zp:=bp.trans_le h.1
  have S:=half_outside an hot zp.le h.2
  have fp:0<Tensor.black a z:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) S.1
  refine ⟨fp,by linarith only [S.2.1],(div_le_iff₀ fp).mpr (by linarith only [S.1]),?_,?_⟩
  · apply (div_le_iff₀ (sq_pos_of_pos zp)).mpr
    have hh:=pow_le_pow_left₀ bp.le h.1 2
    norm_num [b] at hh;linarith
  · exact (pow_le_pow_left₀ zp.le (h.2.trans (by norm_num [c]:c≤1)) 2).trans_eq (by norm_num)

theorem ramp_amplitude {z:ℝ} (h:z∈Icc b c) (t:ℝ):
    (ramp t z)^2≤t^2 ∧ (rampD t z)^2=16*t^2:=by
  have H:hat z∈Icc 0 1:=by rcases h with ⟨l,u⟩;unfold b at l;unfold c at u;unfold hat;constructor <;>linarith
  have A:hat z^2≤(1:ℝ)^2:=pow_le_pow_left₀ H.1 H.2 2
  unfold ramp rampD;rw [mul_pow];simp only [one_pow] at A
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left A (sq_nonneg t)
  · ring

theorem ramp_energy_bound {a k z:ℝ} (an:0≤a) (hot:a<3) (h:z∈Icc b c) (t:ℝ):
    density a k (ramp t) (rampD t) z≤16*(16+2*k^2)*t^2:=by
  let f:=Tensor.black a z
  obtain ⟨F,Fu,Fi,Zi,Zu⟩:=slab_weights an hot h
  obtain ⟨Y,D⟩:=ramp_amplitude h t
  have A:f*(rampD t z)^2≤16*t^2:=by rw [D];simpa only [one_mul] using mul_le_mul_of_nonneg_right Fu (by positivity:0≤16*t^2)
  have C:k^2*(ramp t z)^2*(1/f)≤k^2*t^2*2:=
    mul_le_mul (mul_le_mul_of_nonneg_left Y (sq_nonneg k)) Fi (by positivity) (by positivity)
  calc density a k (ramp t) (rampD t) z =
       (1/z^2)*(f*(rampD t z)^2+k^2*(ramp t z)^2*(1/f)):=by unfold density energy f;ring
       _≤16*(16*t^2+k^2*t^2*2):=mul_le_mul Zi (add_le_add A C) (by dsimp [f];positivity) (by norm_num)
       _=_:=by ring

theorem ramp_flux_bound {a k z:ℝ} (an:0≤a) (hot:a<3) (kl:1≤k) (h:z∈Icc b c) (t:ℝ):
    costate a k (ramp t) (rampD t) z≤18*t^2:=by
  let f:=Tensor.black a z
  obtain ⟨F,Fu,Fi,Zi,Zu⟩:=slab_weights an hot h
  obtain ⟨Y,D⟩:=ramp_amplitude h t
  have K:1/k^2≤1:=by
    have kp:0<k:=by linarith
    apply (div_le_iff₀ (sq_pos_of_pos kp)).mpr
    have kk:=pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num) kl 2
    linarith
  have A:(ramp t z)^2*(1/f)≤t^2*2:=mul_le_mul Y Fi (by positivity) (sq_nonneg t)
  have B:f*(rampD t z)^2*(1/k^2)≤16*t^2:=by
    rw [D]
    simpa only [one_mul,mul_one] using mul_le_mul (mul_le_mul_of_nonneg_right Fu
      (by positivity:0≤16*t^2)) K (by positivity) (by positivity)
  calc costate a k (ramp t) (rampD t) z =
       z^2*((ramp t z)^2*(1/f)+f*(rampD t z)^2*(1/k^2)):=by unfold costate dual f;ring
       _≤1*(t^2*2+16*t^2):=mul_le_mul Zu (add_le_add A B) (by dsimp [f];positivity) zero_le_one
       _=_:=by ring

theorem integrated_ramps {a k:ℝ} (an:0≤a) (hot:a<3) (kl:1≤k):
    trialCost a k ≤16*(16+2*k^2)*(vac k b)^2 ∧ dualCost a k≤18*(flux k b)^2:=by
  have bc:b≤c:=by norm_num [b,c]
  constructor
  · let n:=16*(16+2*k^2)*(vac k b)^2
    have f:IntervalIntegrable (density a k (ramp (vac k b)) (rampD (vac k b))) volume b c:=
      (linearPiece k (vac k b) an hot).finite
    have H:=intervalIntegral.integral_mono_on bc f (intervalIntegrable_const (c:=n))
      (fun _ hz=>ramp_energy_bound an hot hz (vac k b))
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    have nn:0≤n:=by dsimp [n];positivity
    exact H.trans (by change (c-b)*n≤n;norm_num [b,c];linarith)
  · let n:=18*(flux k b)^2
    have f:IntervalIntegrable (costate a k (ramp (flux k b)) (rampD (flux k b))) volume b c:=
      (linearCalibration k (flux k b) an hot).continuousCost.intervalIntegrable_of_Icc bc
    have H:=intervalIntegral.integral_mono_on bc f (intervalIntegrable_const (c:=n))
      (fun _ hz=>ramp_flux_bound an hot kl hz (flux k b))
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    have nn:0≤n:=by dsimp [n];positivity
    exact H.trans (by change (c-b)*n≤n;norm_num [b,c];linarith)

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
