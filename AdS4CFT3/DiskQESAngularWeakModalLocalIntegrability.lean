import AdS4CFT3.DiskQESAngularWeakRadialHeightMoment
import AdS4CFT3.DiskQESAngularInfiniteCompactGreenMeasure

/-!
# Actual scalar moment integrability on every physical interior strip

A true L² height/gradient representative on a compact
physical strip has locally integrable scalar Fourier
moments by finite-measure L²→L¹ and genuine Fubini. Compact
radial smooth tests can therefore be passed between full
chart and local interval weak equations without postulating
that the weak height has pointwise mode regularity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem compact_cos_moment_interval_integrable {z : ℝ×ℝ→ℝ} {r s : ℝ} (RS : r≤s)
    (I : MemLp z 2 (compactGreenMeasure r s)) (q : ℕ) (β : ℝ):
    IntervalIntegrable (weakPointwiseCosMoment z q β) volume r s := by
  let μ:=compactGreenMeasure r s
  letI : IsFiniteMeasure μ:=by unfold μ compactGreenMeasure;infer_instance
  have I0:Integrable z μ:=I.integrable (by norm_num)
  have C:Continuous (fun x:ℝ×ℝ=>cos ((q:ℝ)*x.2+β)):=by fun_prop
  have J:Integrable (fun x=>z x*cos ((q:ℝ)*x.2+β)) μ:=by
    apply I0.norm.mono'
    · exact I0.aestronglyMeasurable.mul C.aestronglyMeasurable
    · exact ae_of_all _ fun x=>by
        rw [norm_mul,Real.norm_eq_abs (cos _)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg (z x))
  unfold μ compactGreenMeasure at J
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le RS]
  exact J.integral_prod_left

theorem compact_supported_scalar_full_chart_eq_interval {f : ℝ→ℝ} {r s : ℝ}
    (R : 0<r) (RS : r<s) (S : s<1) (K : ∀t∉Ioo r s,f t=0):
    (∫t in Ioo (0:ℝ) 1,f t)=(∫t in r..s,f t) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioo (0:ℝ) 1) (fun t T=>K t (fun X=>T ⟨R.trans X.1,X.2.trans S⟩))]
  rw [intervalIntegral.integral_of_le RS.le,integral_Ioc_eq_integral_Ioo]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero K).symm

theorem compact_test_derivative_outside_tsupport {η : ℝ→ℝ} {r s : ℝ}
    (K : tsupport η⊆Ioo r s) {t : ℝ} (T : t∉Ioo r s):
    η t=0 ∧ deriv η t=0 := by
  have N:t∉tsupport η:=fun X=>T (K X)
  have E:η=ᶠ[𝓝 t] fun _=>0:=notMem_tsupport_iff_eventuallyEq.mp N
  exact ⟨E.eq_of_nhds,by rw [E.deriv_eq,deriv_const]⟩

#print axioms compact_cos_moment_interval_integrable
end AdS4CFT3.DiskQES.Angular
