import AdS4CFT3.TwistedABJMActualSplitContinuumEulerInequality
import AdS4CFT3.TwistedFlavorContinuum
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! # Whole-line physical split density and voltage with the exact forced means

Reuse the independently verified half-open physical-coordinate cell
gluing and Lebesgue integral identities. The actual paired orientation
has u=−√k(t−m), where m gives zero mean physical radius. This yields mass
one, exactly zero physical voltage mean, exactly zero radial mean,
and the original microscopic-kernel-derived continuum energy value.
No finite-N convergence is asserted here.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open scoped Classical Topology
open Real Set MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

theorem actual_split_old_flow_integrable{D:Charges}(H:D.positive)(O:D.ordered){μ:ℝ}(M:0<μ):
    Integrable (flow D μ):=
  evalSite_integrable H O M (F:=fun _ _ w=>w) (by simp) (by unfold continuousTest;fun_prop)

theorem actual_split_old_flow_mean{D:Charges}(H:D.positive)(O:D.ordered){μ:ℝ}(M:0<μ):
    (∫u:ℝ,flow D μ u)=0:=by
  have E:=evalSite_integral H O M (F:=fun _ _ w=>w) (by simp) (by unfold continuousTest;fun_prop)
  change (∫u:ℝ,flow D μ u)=_ at E
  rw [E]
  have F:actualSplitCellVoltageMean D μ=
    (tB D μ-tA D μ)*(∫u in (0:ℝ)..1,ltest D μ (fun _ _ w=>w) u)+
    (tC D μ-tB D μ)*(∫u in (0:ℝ)..1,mtest D μ (fun _ _ w=>w) u)+
    (tD D μ-tC D μ)*(∫u in (0:ℝ)..1,rtest D μ (fun _ _ w=>w) u):=by
    simp only [actualSplitCellVoltageMean,moment,wNodes,actualSplitOneNodes,seg,ltest,mtest,rtest,leftCell,midCell,rightCell]
    simp [mix]
  rw [←F,actual_split_cell_voltage_mean_zero H]

theorem actual_split_old_radial_integrable{D:Charges}(H:D.positive)(O:D.ordered){μ:ℝ}(M:0<μ):
    Integrable (fun u=>u*rho D μ u):=
  evalSite_integrable H O M (F:=fun t r _=>t*r) (by simp) (by unfold continuousTest;fun_prop)

theorem actual_split_old_radial_mean{D:Charges}(H:D.positive)(O:D.ordered){μ:ℝ}(M:0<μ):
    (∫u:ℝ,u*rho D μ u)=actualSplitCellRadialMean D μ:=by
  have E:=evalSite_integral H O M (F:=fun t r _=>t*r) (by simp) (by unfold continuousTest;fun_prop)
  change (∫u:ℝ,u*rho D μ u)=_ at E
  rw [E]
  simp only [actualSplitCellRadialMean,moment,rNodes,actualSplitTNodes,seg,ltest,mtest,rtest,leftCell,midCell,rightCell]
  simp only [mul_comm]

def actualSplitPhysicalOrigin(D:Charges)(k:ℝ):ℝ:=
  actualSplitCellRadialMean D (price D)/Real.sqrt k

def actualSplitPhysicalCoordinate(D:Charges)(k t:ℝ):ℝ:=
  -(Real.sqrt k)*(t-actualSplitPhysicalOrigin D k)

def actualSplitPhysicalRho(D:Charges)(k t:ℝ):ℝ:=
  Real.sqrt k*rho D (price D) (actualSplitPhysicalCoordinate D k t)

def actualSplitPhysicalVoltage(D:Charges)(k t:ℝ):ℝ:=
  phase D (price D) (actualSplitPhysicalCoordinate D k t)

theorem actual_split_physical_affine_integral(D:Charges){k:ℝ}(K:0<k)(f:ℝ→ℝ):
    (∫t:ℝ,f (actualSplitPhysicalCoordinate D k t))=(Real.sqrt k)⁻¹*(∫u:ℝ,f u):=by
  let κ:=Real.sqrt k
  let m:=actualSplitPhysicalOrigin D k
  have K0:0<κ:=Real.sqrt_pos.mpr K
  change (∫t:ℝ,(fun z=>f (-κ*z)) (t-m))=_
  simp only [sub_eq_add_neg]
  calc
    _=∫z:ℝ,f (-κ*z):=integral_add_right_eq_self (fun z:ℝ=>f (-κ*z)) (-m)
    _=_:=by rw [Measure.integral_comp_mul_left,inv_neg,abs_neg,abs_of_pos (inv_pos.mpr K0),smul_eq_mul]

theorem actual_split_physical_affine_integrable(D:Charges){k:ℝ}(K:0<k){f:ℝ→ℝ}(F:Integrable f):
    Integrable (fun t=>f (actualSplitPhysicalCoordinate D k t)):=by
  let κ:=Real.sqrt k
  have K0:0<κ:=Real.sqrt_pos.mpr K
  change Integrable (fun t=>(fun u=>f (-κ*u)) (t-actualSplitPhysicalOrigin D k))
  simpa only [sub_eq_add_neg] using (F.comp_mul_left' (neg_ne_zero.mpr K0.ne')).comp_add_right (-actualSplitPhysicalOrigin D k)

theorem actual_split_physical_profile_rho_integrable{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    Integrable (actualSplitPhysicalRho D k):=
  (actual_split_physical_affine_integrable D K (rho_integrable H O (price_pos H))).const_mul _

theorem actual_split_physical_profile_mass{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    (∫t:ℝ,actualSplitPhysicalRho D k t)=1:=by
  unfold actualSplitPhysicalRho
  rw [integral_const_mul,actual_split_physical_affine_integral D K,normalized H O,mul_one,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr K).ne']

theorem actual_split_physical_profile_voltage_integrable{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    Integrable (fun t=>actualSplitPhysicalRho D k t*actualSplitPhysicalVoltage D k t):=by
  have E(t:ℝ):actualSplitPhysicalRho D k t*actualSplitPhysicalVoltage D k t=
      Real.sqrt k*flow D (price D) (actualSplitPhysicalCoordinate D k t):=by
    unfold actualSplitPhysicalRho actualSplitPhysicalVoltage
    rw [mul_assoc,rho_phase H (price_pos H)]
  simp only [E]
  exact (actual_split_physical_affine_integrable D K (actual_split_old_flow_integrable H O (price_pos H))).const_mul _

theorem actual_split_physical_profile_voltage_mean{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    (∫t:ℝ,actualSplitPhysicalRho D k t*actualSplitPhysicalVoltage D k t)=0:=by
  have E(t:ℝ):actualSplitPhysicalRho D k t*actualSplitPhysicalVoltage D k t=
      Real.sqrt k*flow D (price D) (actualSplitPhysicalCoordinate D k t):=by
    unfold actualSplitPhysicalRho actualSplitPhysicalVoltage
    rw [mul_assoc,rho_phase H (price_pos H)]
  simp only [E]
  rw [integral_const_mul,actual_split_physical_affine_integral D K,actual_split_old_flow_mean H O (price_pos H)]
  ring

theorem actual_split_physical_profile_radial_mean{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    (∫t:ℝ,t*actualSplitPhysicalRho D k t)=0:=by
  let κ:=Real.sqrt k
  let m:=actualSplitPhysicalOrigin D k
  let f(u:ℝ):ℝ:=(m-u/κ)*rho D (price D) u
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have E(t:ℝ):t*actualSplitPhysicalRho D k t=κ*f (actualSplitPhysicalCoordinate D k t):=by
    unfold actualSplitPhysicalRho f
    change t*(κ*rho D (price D) _)=κ*((m-(-κ*(t-m))/κ)*rho D (price D) _)
    field_simp [K0.ne']
    ring
  simp only [E]
  rw [integral_const_mul,actual_split_physical_affine_integral D K]
  have I:Integrable (fun u=>rho D (price D) u):=rho_integrable H O (price_pos H)
  have J:Integrable (fun u=>u*rho D (price D) u):=actual_split_old_radial_integrable H O (price_pos H)
  have F:(∫u:ℝ,f u)=m-actualSplitCellRadialMean D (price D)/κ:=by
    unfold f
    have A(u:ℝ):(m-u/κ)*rho D (price D) u=
        m*rho D (price D) u-(u*rho D (price D) u)/κ:=by ring
    simp only [A]
    rw [integral_sub (I.const_mul _) (J.div_const _),integral_const_mul,integral_div,
      normalized H O,actual_split_old_radial_mean H O (price_pos H),mul_one]
  rw [F]
  change κ*(κ⁻¹*(m-actualSplitCellRadialMean D (price D)/κ))=0
  unfold m actualSplitPhysicalOrigin
  ring

theorem actual_split_physical_profile_angle{D:Charges}(H:D.positive){k:ℝ}(K:0<k)(t:ℝ):
    0≤actualSplitPhysicalRho D k t∧actualSplitPhysicalVoltage D k t∈Icc (-D.c) D.a:=by
  have E:=site_kkt H (price_pos H) (actualSplitPhysicalCoordinate D k t)
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) E.density,E.angle⟩

def actualSplitPhysicalContinuumValue(D:Charges)(k:ℝ)(r v:ℝ→ℝ):ℝ:=
  ∫t:ℝ,actualSplitContinuumLocal D k t (r t) (v t)

theorem actual_split_physical_profile_local(D:Charges)(Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t:ℝ):
    let κ:=Real.sqrt k
    let m:=actualSplitPhysicalOrigin D k
    let u:=actualSplitPhysicalCoordinate D k t
    actualSplitContinuumLocal D k t (actualSplitPhysicalRho D k t) (actualSplitPhysicalVoltage D k t)=
      κ^2/(2*Real.pi)*loss D u (rho D (price D) u) (phase D (price D) u)-
        κ^3*m/(2*Real.pi)*(rho D (price D) u*phase D (price D) u):=by
  dsimp only
  unfold actualSplitPhysicalRho actualSplitPhysicalVoltage
  let κ:=Real.sqrt k
  let m:=actualSplitPhysicalOrigin D k
  let u:=actualSplitPhysicalCoordinate D k t
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have Sq:κ^2=k:=Real.sq_sqrt K.le
  have tEq:t=m-u/κ:=by
    unfold u actualSplitPhysicalCoordinate m
    change t=actualSplitPhysicalOrigin D k-(-κ*(t-actualSplitPhysicalOrigin D k))/κ
    field_simp [K0.ne']
    ring
  change actualSplitContinuumLocal D k t (κ*rho D (price D) u) (phase D (price D) u)=_
  nth_rw 1 [←Sq,tEq]
  rw [actual_split_continuum_local_scaled D κ m u _ _ K0.ne']
  unfold loss
  rw [←physical_poly Bal]
  ring

theorem actual_split_physical_profile_local_integrable{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k):
    Integrable (fun t=>actualSplitContinuumLocal D k t (actualSplitPhysicalRho D k t) (actualSplitPhysicalVoltage D k t)):=by
  simp only [actual_split_physical_profile_local D Bal K,rho_phase H (price_pos H)]
  exact ((actual_split_physical_affine_integrable D K (saddle_integrable H O (price_pos H))).const_mul _).sub
    ((actual_split_physical_affine_integrable D K (actual_split_old_flow_integrable H O (price_pos H))).const_mul _)

theorem actual_split_physical_profile_value{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k):
    actualSplitPhysicalContinuumValue D k (actualSplitPhysicalRho D k) (actualSplitPhysicalVoltage D k)=
      Real.sqrt (2*k*D.prod)/(3*Real.pi):=by
  unfold actualSplitPhysicalContinuumValue
  simp only [actual_split_physical_profile_local D Bal K,rho_phase H (price_pos H)]
  let f(u:ℝ):ℝ:=loss D u (rho D (price D) u) (phase D (price D) u)
  let g:=flow D (price D)
  let κ:=Real.sqrt k
  let m:=actualSplitPhysicalOrigin D k
  change (∫t:ℝ,κ^2/(2*Real.pi)*f (actualSplitPhysicalCoordinate D k t)-
    κ^3*m/(2*Real.pi)*g (actualSplitPhysicalCoordinate D k t))=_
  have A:=actual_split_physical_affine_integrable D K (saddle_integrable H O (price_pos H))
  have B:=actual_split_physical_affine_integrable D K (actual_split_old_flow_integrable H O (price_pos H))
  rw [integral_sub (A.const_mul _) (B.const_mul _),integral_const_mul,integral_const_mul,
    actual_split_physical_affine_integral D K f,actual_split_physical_affine_integral D K g]
  have EF:(∫u:ℝ,f u)=2*price D/3:=saddle_value H O
  have EG:(∫u:ℝ,g u)=0:=actual_split_old_flow_mean H O (price_pos H)
  rw [EF,EG]
  have Z:Real.sqrt (2*k*D.prod)=κ*price D:=by unfold κ price;rw [show 2*k*D.prod=k*(2*D.prod) by ring,Real.sqrt_mul K.le]
  rw [Z]
  change κ^2/(2*Real.pi)*(κ⁻¹*(2*price D/3))-κ^3*m/(2*Real.pi)*(κ⁻¹*0)=_
  field_simp [(Real.sqrt_pos.mpr K).ne',Real.pi_ne_zero]
  ring

#print axioms actual_split_physical_profile_mass
#print axioms actual_split_physical_profile_voltage_mean
#print axioms actual_split_physical_profile_radial_mean
#print axioms actual_split_physical_profile_value
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
