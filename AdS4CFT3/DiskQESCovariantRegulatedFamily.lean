import AdS4CFT3.DiskQESCovariantRoughCutoff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Universal finite null-cut area at the actual z-regulator

The integral is on the physical Borel level set, not an interval
postulated by parametrizing the cutoff. The boundary length element
of a null cut at inverse radius b(φ) is R/b(φ). For a uniformly
positive, O(t²)-anchored family the full physical area, minus its
actual (possibly inhomogeneous) perimeter/ε, tends to −2πL².
The lemma is geometric; extremality must be supplied separately.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.RoughCutoff

def familyArea (p : ℝ) (f : ℝ→ℝ→ℝ) := ∫φ in -π..π,ray p (f φ)
def reducedPerimeter (b : ℝ→ℝ) := ∫φ in -π..π,1/b φ

theorem family_measurable {F : ℝ→ℝ→ℝ} (B : Measurable (fun x:ℝ×ℝ=>F x.1 x.2)) (p : ℝ) :
    Measurable (fun φ=>ray p (F φ)) := by
  let D:={x:ℝ×ℝ | x.2∈Ioc (0:ℝ) 1 ∧ p*F x.1 x.2≤x.2}
  let k:=D.indicator (fun x:ℝ×ℝ=>1/x.2^2)
  have S : MeasurableSet D := (measurableSet_Ioc.preimage measurable_snd).inter (measurableSet_le (measurable_const.mul B) measurable_snd)
  have M : Measurable k := (measurable_const.div (measurable_snd.pow_const 2)).indicator S
  have H:=(M.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  convert H using 1; funext φ
  have V:=borel p (B.comp (measurable_const.prodMk measurable_id) : Measurable (F φ))
  exact (integral_indicator V (f:=fun t:ℝ=>1/t^2)).symm

theorem bounds_eventually {m : ℝ} (mp : 0<m) (M C : ℝ) :
    ∀ᶠ p in 𝓝[>] (0:ℝ),band C p M≤m/2 ∧ p*(M+band C p M)≤1 := by
  have c : Continuous (fun p=>band C p M) := by unfold band; fun_prop
  have Z : band C 0 M=0 := by simp [band]
  have l:=c.continuousAt.eventually_lt continuousAt_const (show band C 0 M<m/2 by rw [Z]; exact half_pos mp)
  have d : Continuous (fun p=>p*(M+band C p M)) := continuous_id.mul (continuous_const.add c)
  have r:=d.continuousAt.eventually_lt continuousAt_const (show (0:ℝ)*(M+band C 0 M)<1 by norm_num)
  exact ((l.and r).mono (fun _ h=>⟨h.1.le,h.2.le⟩)).filter_mono nhdsWithin_le_nhds

theorem family_error {F : ℝ→ℝ→ℝ} {b : ℝ→ℝ} (MF : Measurable (fun q:ℝ×ℝ=>F q.1 q.2))
    (MB : Measurable b) {m M C p : ℝ} (H : ∀φ,Trace (F φ) (b φ) m M C)
    (P : 0<p) (S : band C p M≤m/2) (B : p*(M+band C p M)≤1) :
    |familyArea p F-reducedPerimeter b/p+2*π|≤2*π*(2*C*M^2/m^2)*p := by
  let K:=2*C*M^2/m^2; let U:=fun φ=>1/b φ
  have m0:=(H 0).lower_pos
  have bp (φ : ℝ) : 0<b φ := m0.trans_le (H φ).rim.1
  have k0 : 0≤K := div_nonneg (mul_nonneg (mul_nonneg zero_le_two (H 0).curvature) (sq_nonneg _)) (sq_nonneg _)
  have Z (φ : ℝ) : p*(b φ+band C p M)≤1 := (mul_le_mul_of_nonneg_left (add_le_add (H φ).rim.2 (le_rfl : band C p M≤band C p M)) P.le).trans B
  have A (φ : ℝ) : |ray p (F φ)-U φ/p+1|≤K*p := by
    convert uniform_error P (H φ) S (Z φ) using 2 <;> unfold U <;> ring
  have UI : IntervalIntegrable U volume (-π) π := by
    apply (intervalIntegrable_const (c:=1/m)).mono_fun' (measurable_const.div MB).aestronglyMeasurable
    apply ae_of_all _; intro φ
    change ‖1/b φ‖ ≤ 1/m
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (bp φ).le)]
    exact one_div_le_one_div_of_le m0 (H φ).rim.1
  have I : IntervalIntegrable (fun φ=>ray p (F φ)) volume (-π) π := by
    apply (intervalIntegrable_const (c:=1/(p*m)+K*p)).mono_fun' (family_measurable MF p).aestronglyMeasurable
    apply ae_of_all _; intro φ
    have nn : 0≤ray p (F φ) := integral_nonneg (fun _=>by positivity)
    change ‖ray p (F φ)‖ ≤ 1/(p*m)+K*p
    rw [Real.norm_of_nonneg nn]
    have lim : U φ/p≤1/(p*m) := by
      unfold U; rw [div_div]; rw [mul_comm (b φ)]
      exact one_div_le_one_div_of_le (mul_pos P m0) (mul_le_mul_of_nonneg_left (H φ).rim.1 P.le)
    linarith only [ (le_abs_self _).trans (A φ),lim]
  have J:=intervalIntegral.norm_integral_le_of_norm_le_const (a:= -π) (b:=π)
    (f:=fun φ=>ray p (F φ)-U φ/p+1) (C:=K*p) (fun φ _=>by rw [Real.norm_eq_abs]; exact A φ)
  rw [Real.norm_eq_abs,sub_neg_eq_add,abs_of_pos (add_pos pi_pos pi_pos),
    intervalIntegral.integral_add (I.sub (UI.div_const p)) intervalIntegrable_const,
    intervalIntegral.integral_sub I (UI.div_const p),intervalIntegral.integral_div,intervalIntegral.integral_const] at J
  simp only [sub_neg_eq_add,smul_eq_mul,mul_one] at J
  change |(∫φ in -π..π,ray p (F φ))-(∫φ in -π..π,U φ)/p+2*π|≤_
  rw [←two_mul π] at J
  linarith only [J]

theorem true_finite_area {F : ℝ→ℝ→ℝ} {b : ℝ→ℝ} (MF : Measurable (fun q:ℝ×ℝ=>F q.1 q.2))
    (MB : Measurable b) {m M C : ℝ} (H : ∀φ,Trace (F φ) (b φ) m M C) :
    Tendsto (fun p=>familyArea p F-reducedPerimeter b/p) (𝓝[>] (0:ℝ)) (𝓝 (-2*π)) := by
  have E := bounds_eventually (H 0).lower_pos M C
  have K : Tendsto (fun p:ℝ=>2*π*(2*C*M^2/m^2)*p) (𝓝[>] 0) (𝓝 0) := by
    have id0 : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,id_eq] using id0.const_mul (2*π*(2*C*M^2/m^2))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ K
  filter_upwards [self_mem_nhdsWithin,E] with p (P:0<p) S
  simpa only [Real.norm_eq_abs,neg_mul,sub_neg_eq_add] using family_error MF MB H P S.1 S.2

#print axioms family_measurable
#print axioms true_finite_area
end AdS4CFT3.DiskQES.RoughCutoff
