import AdS4CFT3.ThermalHairPolarAbelDensity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonzero ordinary Cauchy volume stays nonzero at the conformal boundary

The object transported is r³ times the volume of five raw solutions.
Starting merely from continuous one-sided data at the matching radius,
its limit is a nonzero exponential, not merely a finite determinant.
The radial coefficient needs integrability only on one far tail.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
open Set Filter Complex MeasureTheory
open scoped Topology Interval

def primitive (q : ℝ→ℂ) (c x : ℝ) :=∫r in c..x,q r

theorem normalized_transport {a : ℝ} {q w : ℝ→ℂ} (Q : ContinuousOn q (Ici a))
    (J : ∀r,a<r → HasDerivAt w (q r*w r) r) {c t : ℝ} (ac : a<c) (at' : a<t) :
    w t=Complex.exp (primitive q c t)*w c := by
  have p (r : ℝ) (e : a<r) : HasDerivAt (primitive q c) (q r) r:=by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (Q.mono (show uIcc c r⊆Ici a from fun _ h=>(le_min ac.le e.le).trans h.1)).intervalIntegrable
    · have C:=Q.mono (Ioi_subset_Ici_self (a:=a))
      exact C.stronglyMeasurableAtFilter isOpen_Ioi _ e
    · exact Q.continuousAt (Ici_mem_nhds e)
  let u:=fun r=>Complex.exp (-(primitive q c r))*w r
  have z (r : ℝ) (e : a<r) : HasDerivAt u 0 r:=by
    apply (((p r e).neg.cexp).fun_mul (J r e)).congr_deriv;ring
  have h:u t=u c:=isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r e=>(z r e).differentiableAt.differentiableWithinAt) (fun r e=>(z r e).deriv) at' ac
  dsimp [u] at h
  rw [show primitive q c c=0 by simp [primitive],neg_zero,Complex.exp_zero,one_mul,Complex.exp_neg] at h
  exact (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mp h

theorem nonzero_terminal {a : ℝ} {q w : ℝ→ℂ} (Q : ContinuousOn q (Ici a))
    (C : ContinuousWithinAt w (Ici a) a) (J : ∀r,a<r → HasDerivAt w (q r*w r) r)
    (I : ∃c : ℝ,a<c ∧ IntegrableOn q (Ioi c)) (init : w a≠0) :
    ∃K : ℂ,K≠0 ∧ Tendsto w atTop (𝓝 K) := by
  obtain ⟨c,ac,T⟩:=I
  have n:w c≠0:=by
    intro h
    have U : w=ᶠ[𝓝[>]a] fun _=>0:=by
      filter_upwards [self_mem_nhdsWithin] with r er
      rw [normalized_transport Q J ac er,h,mul_zero]
    exact init (tendsto_nhds_unique (C.mono Ioi_subset_Ici_self) (tendsto_const_nhds.congr' U.symm))
  let K:=Complex.exp (∫r in Ioi c,q r)*w c
  refine ⟨K,mul_ne_zero (Complex.exp_ne_zero _) n,?_⟩
  have t:=Complex.continuous_exp.continuousAt.tendsto.comp (intervalIntegral_tendsto_integral_Ioi c T tendsto_id)
  apply (t.mul_const (w c)).congr'
  filter_upwards [eventually_gt_atTop a] with r er using (normalized_transport Q J ac er).symm

theorem renormalized_jet {Y : ℝ→Five} {d s Z p : ℝ→ℝ} {γ z : ℂ} {r : ℝ} (rp : 0<r)
    (j : HasDerivAt (fun t=>(Y t).det) (traceLoad r (d r) (s r) (Z r) (p r) γ z*(Y r).det) r) :
    HasDerivAt (fun t : ℝ=>(t:ℂ)^3*(Y t).det)
      (rate d s Z p γ z r*((r:ℂ)^3*(Y r).det)) r := by
  have k:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  apply ((k.fun_pow 3).fun_mul j).congr_deriv
  unfold rate;field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;> ring

#print axioms normalized_transport
#print axioms nonzero_terminal
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
