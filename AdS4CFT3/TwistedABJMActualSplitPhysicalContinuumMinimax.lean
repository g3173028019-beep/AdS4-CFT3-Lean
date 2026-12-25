import AdS4CFT3.TwistedABJMActualSplitPhysicalContinuumProfile
/-! # Whole-real-line physical normalized split continuum minimax

The genuine kernel mass fixes bethePoly/(2π). Reversing/scaling the
archived three-cell profile and translating its physical radial mean
adds only the angular mean Lagrange term. Against any ordinary
integrable density/angular competitor with the actual mass and voltage
mean constraints, that extra term integrates to zero. The exact
pointwise convex and concave quadratures therefore give the sharp
two-sided physical minimax comparison on the whole real line.
No assertion of discrete empirical convergence is included.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open scoped Classical Topology
open Real Set MeasureTheory Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

theorem actual_split_physical_local_shifted(D:Charges)(Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t r v:ℝ):
    let κ:=Real.sqrt k
    let m:=actualSplitPhysicalOrigin D k
    let u:=actualSplitPhysicalCoordinate D k t
    actualSplitContinuumLocal D k t r v=
      κ^2/(2*Real.pi)*loss D u (r/κ) v-k*m/(2*Real.pi)*r*v:=by
  dsimp only
  let κ:=Real.sqrt k
  let m:=actualSplitPhysicalOrigin D k
  let u:=actualSplitPhysicalCoordinate D k t
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have Sq:κ^2=k:=Real.sq_sqrt K.le
  change actualSplitContinuumLocal D k t r v=κ^2/(2*Real.pi)*loss D u (r/κ) v-k*m/(2*Real.pi)*r*v
  unfold actualSplitContinuumLocal loss
  rw [physical_poly Bal,←Sq]
  unfold u actualSplitPhysicalCoordinate
  change _=κ^2/(2*Real.pi)*(-κ*(t-m)*(r/κ)*v+P D v*(r/κ)^2)-κ^2*m/(2*Real.pi)*r*v
  field_simp [K0.ne',Real.pi_ne_zero]
  ring

theorem actual_split_physical_local_radial_floor{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t r:ℝ)(R:0≤r):
    let s:=actualSplitPhysicalRho D k t
    let v:=actualSplitPhysicalVoltage D k t
    actualSplitContinuumLocal D k t s v+
      (Real.sqrt k*price D)/(2*Real.pi)*(r-s)-
      k*actualSplitPhysicalOrigin D k/(2*Real.pi)*(r-s)*v≤
      actualSplitContinuumLocal D k t r v:=by
  dsimp only
  let κ:=Real.sqrt k
  let m:=actualSplitPhysicalOrigin D k
  let u:=actualSplitPhysicalCoordinate D k t
  let s:=rho D (price D) u
  let v:=phase D (price D) u
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have Sq:κ^2=k:=Real.sq_sqrt K.le
  have J:=site_kkt H (price_pos H) u
  have A:=density_floor J (show 0≤r/κ from div_nonneg R K0.le)
  have G:0≤P D v*(r/κ-s)^2:=mul_nonneg (P_nonneg H O J.angle) (sq_nonneg _)
  have A0:loss D u s v+price D*(r/κ-s)≤loss D u (r/κ) v:=by linarith
  have M:=mul_le_mul_of_nonneg_left A0 (show 0≤κ^2/(2*Real.pi) by positivity)
  simp only [actual_split_physical_local_shifted D Bal K]
  change κ^2/(2*Real.pi)*loss D u ((κ*s)/κ) v-k*m/(2*Real.pi)*(κ*s)*v+
    κ*price D/(2*Real.pi)*(r-κ*s)-k*m/(2*Real.pi)*(r-κ*s)*v≤
      κ^2/(2*Real.pi)*loss D u (r/κ) v-k*m/(2*Real.pi)*r*v
  rw [mul_div_cancel_left₀ _ K0.ne']
  have E:κ*price D/(2*Real.pi)*(r-κ*s)=κ^2/(2*Real.pi)*(price D*(r/κ-s)):=by
    field_simp [K0.ne',Real.pi_ne_zero]
  rw [E]
  linarith [M]

theorem actual_split_physical_local_angular_ceiling{D:Charges}(H:D.positive)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t b:ℝ)(B:b∈Icc (-D.c) D.a):
    let s:=actualSplitPhysicalRho D k t
    let v:=actualSplitPhysicalVoltage D k t
    actualSplitContinuumLocal D k t s b+
      k*actualSplitPhysicalOrigin D k/(2*Real.pi)*s*(b-v)≤
      actualSplitContinuumLocal D k t s v:=by
  dsimp only
  let κ:=Real.sqrt k
  let m:=actualSplitPhysicalOrigin D k
  let u:=actualSplitPhysicalCoordinate D k t
  let s:=rho D (price D) u
  let v:=phase D (price D) u
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have J:=site_kkt H (price_pos H) u
  have A:=voltage_gap J B
  have Sum:0≤D.sum:=by rcases H with ⟨a,b,c,d⟩;unfold Charges.sum;positivity
  have G:0≤(D.sum/2)*s^2*(b-v)^2:=by positivity
  have A0:loss D u s b≤loss D u s v:=by linarith
  have M:=mul_le_mul_of_nonneg_left A0 (show 0≤κ^2/(2*Real.pi) by positivity)
  simp only [actual_split_physical_local_shifted D Bal K]
  change κ^2/(2*Real.pi)*loss D u ((κ*s)/κ) b-k*m/(2*Real.pi)*(κ*s)*b+
    k*m/(2*Real.pi)*(κ*s)*(b-v)≤κ^2/(2*Real.pi)*loss D u ((κ*s)/κ) v-k*m/(2*Real.pi)*(κ*s)*v
  rw [mul_div_cancel_left₀ _ K0.ne']
  linarith

theorem actual_split_physical_continuum_minimax{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(r b:ℝ→ℝ)
    (Ri:Integrable r)(Rm:(∫t:ℝ,r t)=1)(Rp:0≤ᵐ[volume] r)
    (B:∀ᵐ t:ℝ,b t∈Icc (-D.c) D.a)
    (RV:Integrable (fun t=>r t*actualSplitPhysicalVoltage D k t))
    (RV0:(∫t:ℝ,r t*actualSplitPhysicalVoltage D k t)=0)
    (SB:Integrable (fun t=>actualSplitPhysicalRho D k t*b t))
    (SB0:(∫t:ℝ,actualSplitPhysicalRho D k t*b t)=0)
    (IR:Integrable (fun t=>actualSplitContinuumLocal D k t (r t) (actualSplitPhysicalVoltage D k t)))
    (IB:Integrable (fun t=>actualSplitContinuumLocal D k t (actualSplitPhysicalRho D k t) (b t))):
    actualSplitPhysicalContinuumValue D k (actualSplitPhysicalRho D k) b≤
      Real.sqrt (2*k*D.prod)/(3*Real.pi)∧
    Real.sqrt (2*k*D.prod)/(3*Real.pi)≤actualSplitPhysicalContinuumValue D k r (actualSplitPhysicalVoltage D k):=by
  let s:=actualSplitPhysicalRho D k
  let v:=actualSplitPhysicalVoltage D k
  let C:ℝ:=Real.sqrt k*price D/(2*Real.pi)
  let M:ℝ:=k*actualSplitPhysicalOrigin D k/(2*Real.pi)
  have Is:Integrable s:=actual_split_physical_profile_rho_integrable H O K
  have Iv:Integrable (fun t=>s t*v t):=actual_split_physical_profile_voltage_integrable H O K
  have V0:(∫t:ℝ,s t*v t)=0:=actual_split_physical_profile_voltage_mean H O K
  have S0:(∫t:ℝ,s t)=1:=actual_split_physical_profile_mass H O K
  have A:Integrable (fun t=>actualSplitContinuumLocal D k t (s t) (v t)):=actual_split_physical_profile_local_integrable H O Bal K
  have B1:Integrable (fun t=>C*(r t-s t)):=(Ri.sub Is).const_mul _
  have B2:Integrable (fun t=>M*(r t-s t)*v t):=by
    have E(t:ℝ):M*(r t-s t)*v t=M*(r t*v t-s t*v t):=by ring
    simp only [E]
    exact (RV.sub Iv).const_mul _
  have B3:Integrable (fun t=>M*s t*(b t-v t)):=by
    have E(t:ℝ):M*s t*(b t-v t)=M*(s t*b t-s t*v t):=by ring
    simp only [E]
    exact (SB.sub Iv).const_mul _
  rw [←actual_split_physical_profile_value H O Bal K]
  constructor
  · have I:(∫t:ℝ,actualSplitContinuumLocal D k t (s t) (b t)+M*s t*(b t-v t))≤
        ∫t:ℝ,actualSplitContinuumLocal D k t (s t) (v t):=by
      apply integral_mono_ae (IB.add B3) A
      filter_upwards [B] with t Bt
      exact actual_split_physical_local_angular_ceiling H Bal K t (b t) Bt
    have E(t:ℝ):M*s t*(b t-v t)=M*(s t*b t-s t*v t):=by ring
    rw [integral_add IB B3] at I
    simp only [E] at I
    rw [integral_const_mul,integral_sub SB Iv,SB0,V0,sub_self,mul_zero,add_zero] at I
    exact I
  · have I:(∫t:ℝ,actualSplitContinuumLocal D k t (s t) (v t)+C*(r t-s t)-M*(r t-s t)*v t)≤
        ∫t:ℝ,actualSplitContinuumLocal D k t (r t) (v t):=by
      apply integral_mono_ae ((A.add B1).sub B2) IR
      filter_upwards [Rp] with t Rt
      exact actual_split_physical_local_radial_floor H O Bal K t (r t) Rt
    have E(t:ℝ):M*(r t-s t)*v t=M*(r t*v t-s t*v t):=by ring
    rw [integral_sub (f:=fun t=>actualSplitContinuumLocal D k t (s t) (v t)+C*(r t-s t)) (g:=fun t=>M*(r t-s t)*v t) (A.add B1) B2,
      integral_add (f:=fun t=>actualSplitContinuumLocal D k t (s t) (v t)) (g:=fun t=>C*(r t-s t)) A B1,integral_const_mul,integral_sub Ri Is,Rm,S0,sub_self,mul_zero,add_zero] at I
    simp only [E] at I
    rw [integral_const_mul,integral_sub RV Iv,RV0,V0,sub_self,mul_zero,sub_zero] at I
    exact I

#print axioms actual_split_physical_continuum_minimax
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
