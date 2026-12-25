import AdS4CFT3.TwistedABJMActualSplitPhysicalContinuumMinimax
/-! # Whole-line actual split minimax in the final physical radial gauge

After the actual common real shift cancels the original real residual,
there is no need to constrain the density first moment or impose a
test-voltage mean constraint. Compare with the uncentered continuum
coordinate u=−√k t. The true profile is still mass-normalized and has
zero own voltage mean. Pointwise physical density and angle inequalities
give the sharp full-line minimax value for arbitrary nonnegative
integrable mass-one densities and bounded physical test voltages,
without restrictions on their competing voltage means.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open scoped Classical Topology
open Real Set MeasureTheory Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

def actualSplitUncenteredRho(D:Charges)(k t:ℝ):ℝ:=
  Real.sqrt k*rho D (price D) (-(Real.sqrt k)*t)

def actualSplitUncenteredVoltage(D:Charges)(k t:ℝ):ℝ:=
  phase D (price D) (-(Real.sqrt k)*t)

theorem actual_split_uncentered_affine_integral{k:ℝ}(K:0<k)(f:ℝ→ℝ):
    (∫t:ℝ,f (-(Real.sqrt k)*t))=(Real.sqrt k)⁻¹*(∫u:ℝ,f u):=by
  rw [Measure.integral_comp_mul_left,inv_neg,abs_neg,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr K)),smul_eq_mul]

theorem actual_split_uncentered_rho_integrable{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    Integrable (actualSplitUncenteredRho D k):=
  ((rho_integrable H O (price_pos H)).comp_mul_left' (neg_ne_zero.mpr (Real.sqrt_pos.mpr K).ne')).const_mul _

theorem actual_split_uncentered_rho_mass{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    (∫t:ℝ,actualSplitUncenteredRho D k t)=1:=by
  unfold actualSplitUncenteredRho
  rw [integral_const_mul,actual_split_uncentered_affine_integral K,normalized H O,mul_one,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr K).ne']

theorem actual_split_uncentered_profile_angle{D:Charges}(H:D.positive){k:ℝ}(K:0<k)(t:ℝ):
    0≤actualSplitUncenteredRho D k t∧actualSplitUncenteredVoltage D k t∈Icc (-D.c) D.a:=by
  have E:=site_kkt H (price_pos H) (-(Real.sqrt k)*t)
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) E.density,E.angle⟩

theorem actual_split_uncentered_voltage_mean{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    (∫t:ℝ,actualSplitUncenteredRho D k t*actualSplitUncenteredVoltage D k t)=0:=by
  unfold actualSplitUncenteredRho actualSplitUncenteredVoltage
  simp_rw [mul_assoc,rho_phase H (price_pos H)]
  rw [integral_const_mul,actual_split_uncentered_affine_integral K,actual_split_old_flow_mean H O (price_pos H)]
  ring

theorem actual_split_uncentered_local_scale(D:Charges)(Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t r v:ℝ):
    actualSplitContinuumLocal D k t r v=(Real.sqrt k)^2/(2*Real.pi)*
      loss D (-(Real.sqrt k)*t) (r/(Real.sqrt k)) v:=by
  let κ:=Real.sqrt k
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have Sq:κ^2=k:=Real.sq_sqrt K.le
  unfold actualSplitContinuumLocal loss
  rw [physical_poly Bal]
  change (r^2*P D v-k*t*r*v)/(2*Real.pi)=κ^2/(2*Real.pi)*(-κ*t*(r/κ)*v+P D v*(r/κ)^2)
  nth_rw 1 [←Sq]
  field_simp [K0.ne',Real.pi_ne_zero]
  ring

theorem actual_split_uncentered_profile_integrable{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    {k:ℝ}(K:0<k):
    Integrable (fun t=>actualSplitContinuumLocal D k t (actualSplitUncenteredRho D k t) (actualSplitUncenteredVoltage D k t)):=by
  simp only [actual_split_uncentered_local_scale D Bal K,actualSplitUncenteredRho,actualSplitUncenteredVoltage,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr K).ne']
  exact ((saddle_integrable H O (price_pos H)).comp_mul_left' (neg_ne_zero.mpr (Real.sqrt_pos.mpr K).ne')).const_mul _

theorem actual_split_uncentered_profile_value{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    {k:ℝ}(K:0<k):
    actualSplitPhysicalContinuumValue D k (actualSplitUncenteredRho D k) (actualSplitUncenteredVoltage D k)=
      Real.sqrt (2*k*D.prod)/(3*Real.pi):=by
  unfold actualSplitPhysicalContinuumValue
  simp only [actual_split_uncentered_local_scale D Bal K,actualSplitUncenteredRho,actualSplitUncenteredVoltage,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr K).ne']
  let f(u:ℝ):ℝ:=loss D u (rho D (price D) u) (phase D (price D) u)
  let κ:=Real.sqrt k
  change (∫t:ℝ,κ^2/(2*Real.pi)*f (-κ*t))=_
  rw [integral_const_mul,actual_split_uncentered_affine_integral K f,
    show (∫u:ℝ,f u)=2*price D/3 from saddle_value H O]
  have Z:Real.sqrt (2*k*D.prod)=κ*price D:=by unfold κ price;rw [show 2*k*D.prod=k*(2*D.prod) by ring,Real.sqrt_mul K.le]
  rw [Z]
  change κ^2/(2*Real.pi)*(κ⁻¹*(2*price D/3))=_
  have K0:κ≠0:=(Real.sqrt_pos.mpr K).ne'
  field_simp [K0,Real.pi_ne_zero]

theorem actual_split_uncentered_local_radial_floor{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t r:ℝ)(R:0≤r):
    actualSplitContinuumLocal D k t (actualSplitUncenteredRho D k t) (actualSplitUncenteredVoltage D k t)+
      (Real.sqrt k*price D)/(2*Real.pi)*(r-actualSplitUncenteredRho D k t)≤
      actualSplitContinuumLocal D k t r (actualSplitUncenteredVoltage D k t):=by
  let κ:=Real.sqrt k
  let u:= -κ*t
  let s:=rho D (price D) u
  let v:=phase D (price D) u
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have J:=site_kkt H (price_pos H) u
  have A:=density_floor J (show 0≤r/κ from div_nonneg R K0.le)
  have G:0≤P D v*(r/κ-s)^2:=mul_nonneg (P_nonneg H O J.angle) (sq_nonneg _)
  have A0:loss D u s v+price D*(r/κ-s)≤loss D u (r/κ) v:=by linarith
  have M:=mul_le_mul_of_nonneg_left A0 (show 0≤κ^2/(2*Real.pi) by positivity)
  simp only [actual_split_uncentered_local_scale D Bal K]
  change κ^2/(2*Real.pi)*loss D u ((κ*s)/κ) v+
    κ*price D/(2*Real.pi)*(r-κ*s)≤κ^2/(2*Real.pi)*loss D u (r/κ) v
  rw [mul_div_cancel_left₀ _ K0.ne']
  have E:κ*price D/(2*Real.pi)*(r-κ*s)=κ^2/(2*Real.pi)*(price D*(r/κ-s)):=by
    field_simp [K0.ne',Real.pi_ne_zero]
  rw [E]
  linarith [M]

theorem actual_split_uncentered_local_angular_ceiling{D:Charges}(H:D.positive)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t b:ℝ)(B:b∈Icc (-D.c) D.a):
    actualSplitContinuumLocal D k t (actualSplitUncenteredRho D k t) b≤
      actualSplitContinuumLocal D k t (actualSplitUncenteredRho D k t) (actualSplitUncenteredVoltage D k t):=by
  let κ:=Real.sqrt k
  let u:= -κ*t
  let s:=rho D (price D) u
  let v:=phase D (price D) u
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have J:=site_kkt H (price_pos H) u
  have A:=voltage_gap J B
  have S:0≤D.sum:=by rcases H with ⟨a,b,c,d⟩;unfold Charges.sum;positivity
  have G:0≤(D.sum/2)*s^2*(b-v)^2:=by positivity
  have A0:loss D u s b≤loss D u s v:=by linarith
  simp only [actual_split_uncentered_local_scale D Bal K]
  change κ^2/(2*Real.pi)*loss D u ((κ*s)/κ) b≤κ^2/(2*Real.pi)*loss D u ((κ*s)/κ) v
  rw [mul_div_cancel_left₀ _ K0.ne']
  exact mul_le_mul_of_nonneg_left A0 (by positivity)

theorem actual_split_uncentered_continuum_minimax{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(r b:ℝ→ℝ)
    (Ri:Integrable r)(Rm:(∫t:ℝ,r t)=1)(Rp:0≤ᵐ[volume] r)
    (B:∀ᵐ t:ℝ,b t∈Icc (-D.c) D.a)
    (IR:Integrable (fun t=>actualSplitContinuumLocal D k t (r t) (actualSplitUncenteredVoltage D k t)))
    (IB:Integrable (fun t=>actualSplitContinuumLocal D k t (actualSplitUncenteredRho D k t) (b t))):
    actualSplitPhysicalContinuumValue D k (actualSplitUncenteredRho D k) b≤
      Real.sqrt (2*k*D.prod)/(3*Real.pi)∧
    Real.sqrt (2*k*D.prod)/(3*Real.pi)≤actualSplitPhysicalContinuumValue D k r (actualSplitUncenteredVoltage D k):=by
  let s:=actualSplitUncenteredRho D k
  let v:=actualSplitUncenteredVoltage D k
  let C:ℝ:=Real.sqrt k*price D/(2*Real.pi)
  have Is:Integrable s:=actual_split_uncentered_rho_integrable H O K
  have S0:(∫t:ℝ,s t)=1:=actual_split_uncentered_rho_mass H O K
  have A:Integrable (fun t=>actualSplitContinuumLocal D k t (s t) (v t)):=actual_split_uncentered_profile_integrable H O Bal K
  have B1:Integrable (fun t=>C*(r t-s t)):=(Ri.sub Is).const_mul _
  rw [←actual_split_uncentered_profile_value H O Bal K]
  constructor
  · apply integral_mono_ae IB A
    filter_upwards [B] with t Bt
    exact actual_split_uncentered_local_angular_ceiling H Bal K t (b t) Bt
  · have I:(∫t:ℝ,actualSplitContinuumLocal D k t (s t) (v t)+C*(r t-s t))≤
        ∫t:ℝ,actualSplitContinuumLocal D k t (r t) (v t):=by
      apply integral_mono_ae (A.add B1) IR
      filter_upwards [Rp] with t Rt
      exact actual_split_uncentered_local_radial_floor H O Bal K t (r t) Rt
    rw [integral_add (f:=fun t=>actualSplitContinuumLocal D k t (s t) (v t)) (g:=fun t=>C*(r t-s t)) A B1,
      integral_const_mul,integral_sub Ri Is,Rm,S0,sub_self,mul_zero,add_zero] at I
    exact I

#print axioms actual_split_uncentered_continuum_minimax
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
