import AdS4CFT3.DiskThermalShapeJet
/-! The second-order disk functional has a genuine global quadratic
minimum over finite-kinetic radial first variations with fixed boundary.
The horizon/cap flux vanishes at t=1 and the anchored variation at t=0. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set Filter MeasureTheory
open scoped Topology

def fluxShape (t:ℝ):ℝ:= -3*(1-t^2)^2/8
def trialPolynomial (t:ℝ):ℝ:=(1-t^2)*(-63*t^6+6*t^4+9*t^2)/128
def quadraticArea (v p:ℝ→ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,quadratic t (v t) (p t)
def admissibleShape (v p:ℝ→ℝ):Prop:=
    ContinuousOn v (Icc 0 1) ∧ ContinuousOn p (Icc 0 1) ∧ v 0=0 ∧
      (∀t∈Ioo (0:ℝ) 1,HasDerivAt v (p t) t) ∧
      IntegrableOn (fun t=>quadratic t (v t) (p t)) (Ioo (0:ℝ) 1)

theorem trial_polynomial {t:ℝ}(ht:t∈Ioo 0 1):
    quadratic t (trial t) (trialD t)=trialPolynomial t:=by
  unfold quadratic kinetic sourceV sourceD constTerm trial trialD trialPolynomial
  field_simp [ht.1.ne'];ring

theorem trial_poly_integral :
    (∫t in Ioo (0:ℝ) 1,trialPolynomial t)= -1/280:=by
  let F:=fun t:ℝ=>(7*t^9-69*t^7/7-3*t^5/5+3*t^3)/128
  have ic:IntervalIntegrable trialPolynomial volume 0 1:=((show Continuous trialPolynomial by unfold trialPolynomial;fun_prop).continuousOn.intervalIntegrable)
  have C:ContinuousOn F (Icc 0 1):=by unfold F;fun_prop
  have d(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivAt F (trialPolynomial t) t:=by
    unfold F
    convert ((((((hasDerivAt_id' t).pow 9).const_mul 7).fun_sub (((hasDerivAt_id' t).pow 7).const_mul (69/7))).fun_sub (((hasDerivAt_id' t).pow 5).const_mul (3/5))).fun_add (((hasDerivAt_id' t).pow 3).const_mul 3)).div_const 128 using 1
    · funext x; simp only [Pi.pow_apply];ring
    · unfold trialPolynomial;norm_num <;>ring
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C d ic
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at e
  norm_num [F] at e
  convert e using 1 <;> norm_num

theorem trial_area :
    quadraticArea trial trialD= -1/280:=by
  unfold quadraticArea
  have h:(∫t in Ioo (0:ℝ) 1,quadratic t (trial t) (trialD t))=
      ∫t in Ioo (0:ℝ) 1,trialPolynomial t:=by
    apply setIntegral_congr_fun measurableSet_Ioo;intro t ht;exact trial_polynomial ht
  rw [h,trial_poly_integral]

theorem trial_admissible:admissibleShape trial trialD:=by
  refine ⟨(show Continuous trial by unfold trial;fun_prop).continuousOn,
    (show Continuous trialD by unfold trialD;fun_prop).continuousOn,
    by simp [trial],fun t _=>trial_derivative t,?_⟩
  have ic:IntegrableOn trialPolynomial (Ioo (0:ℝ) 1):=
    ((show Continuous trialPolynomial by unfold trialPolynomial;fun_prop).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  apply ic.congr_fun _ measurableSet_Ioo
  intro t ht;exact (trial_polynomial ht).symm

set_option maxHeartbeats 500000 in
theorem flux_boundary_cancel {v p:ℝ→ℝ}(hv:admissibleShape v p):
    (∫t in Ioo (0:ℝ) 1,fluxShape t*(p t-trialD t)+sourceV t*(v t-trial t))=0:=by
  let F:=fun t=>fluxShape t*(v t-trial t)
  have Ct:ContinuousOn trial (Icc 0 1):=(show Continuous trial by unfold trial;fun_prop).continuousOn
  have Cd:ContinuousOn trialD (Icc 0 1):=(show Continuous trialD by unfold trialD;fun_prop).continuousOn
  have Cf:Continuous fluxShape:=by unfold fluxShape;fun_prop
  have Cv:Continuous sourceV:=by unfold sourceV;fun_prop
  have cont:ContinuousOn F (Icc 0 1):=Cf.continuousOn.mul (hv.1.sub Ct)
  have C:ContinuousOn (fun t=>fluxShape t*(p t-trialD t)+sourceV t*(v t-trial t)) (Icc 0 1):=
    (Cf.continuousOn.mul (hv.2.1.sub Cd)).add (Cv.continuousOn.mul (hv.1.sub Ct))
  have i:IntervalIntegrable (fun t=>fluxShape t*(p t-trialD t)+sourceV t*(v t-trial t)) volume 0 1:=by
    rw [←uIcc_of_le zero_le_one] at C;exact C.intervalIntegrable
  have d(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivAt F (fluxShape t*(p t-trialD t)+sourceV t*(v t-trial t)) t:=by
    have D:HasDerivAt fluxShape (sourceV t) t:=flux_derivative t
    have hd:=D.fun_mul ((hv.2.2.2.1 t ht).fun_sub (trial_derivative t))
    apply hd.congr_deriv
    ring
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cont d i
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at e
  simpa [F,fluxShape,trial,hv.2.2.1] using e

theorem quadratic_global_min {v p:ℝ→ℝ}(hv:admissibleShape v p):
    -1/280≤quadraticArea v p:=by
  let cross:=fun t:ℝ=>fluxShape t*(p t-trialD t)+sourceV t*(v t-trial t)
  have Eq:(∀t∈Ioo (0:ℝ) 1,quadratic t (trial t) (trialD t)+cross t≤quadratic t (v t) (p t)):=by
    intro t ht
    have h:=quadratic_completion t (v t) (p t)
    rw [trial_flux ht] at h
    have hk:0≤kinetic t:=div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le)) (sq_nonneg t)
    have n:0≤kinetic t*(p t-trialD t)^2/2:=by positivity
    unfold cross fluxShape
    linarith
  have ic:IntegrableOn cross (Ioo (0:ℝ) 1):=by
    have Ct:ContinuousOn trial (Icc 0 1):= (show Continuous trial by unfold trial;fun_prop).continuousOn
    have Cd:ContinuousOn trialD (Icc 0 1):=(show Continuous trialD by unfold trialD;fun_prop).continuousOn
    have Cf:Continuous fluxShape:=by unfold fluxShape;fun_prop
    have Cv:Continuous sourceV:=by unfold sourceV;fun_prop
    have C:ContinuousOn cross (Icc 0 1):=(Cf.continuousOn.mul (hv.2.1.sub Cd)).add (Cv.continuousOn.mul (hv.1.sub Ct))
    exact C.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have it:=trial_admissible.2.2.2.2
  have h:=integral_mono_ae (it.add ic) hv.2.2.2.2
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact Eq t ht)
  change (∫t in Ioo (0:ℝ) 1,quadratic t (trial t) (trialD t)+cross t)≤quadraticArea v p at h
  rw [integral_add it ic] at h
  change quadraticArea trial trialD+(∫t in Ioo (0:ℝ) 1,cross t)≤_ at h
  rw [trial_area,flux_boundary_cancel hv,add_zero] at h
  exact h

#print axioms trial_area
#print axioms quadratic_global_min
end AdS4CFT3.DiskThermal
