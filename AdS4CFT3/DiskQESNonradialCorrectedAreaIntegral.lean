import AdS4CFT3.DiskQESNonradialCorrectedAreaCore

/-!
# True integrated area change on the full disk after cubic displacement

With finite Jacobi energies of h₀ and h₃, the rationalized correction
quotient is dominated by the two energies and converges pointwise
to the measured bilinear Jacobi form. This gives the exact full
product-measure limit for the shifted graph, including regions
arbitrarily close to the physical rim/axis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic
open AnnularRT

def fullCross (p q r s : ℝ×ℝ→ℝ) (x : ℝ×ℝ) := crossDensity x.1 (p x) (q x) (r x) (s x)
def correctedAreaDefect (p q r s : ℝ×ℝ→ℝ) (eps : ℝ) :=
  fullAreaDefect (fun x=>p x+eps^2*r x) (fun x=>q x+eps^2*s x) eps

def fullCorrectionQuot (p q r s : ℝ×ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  areaCorrectionQuot eps x.1 (p x) (q x) (r x) (s x)

theorem corrected_quad_integrable {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure) (eps : ℝ):
    Integrable (fullQuad (fun x=>p x+eps^2*r x) (fun x=>q x+eps^2*s x)) diskMeasure := by
  have A : Integrable (fun x=>2*fullQuad p q x+2*eps^4*fullQuad r s x) diskMeasure :=
    (I.const_mul 2).add (J.const_mul (2*eps^4))
  apply A.mono'
  · have H : AEMeasurable (fun x:ℝ×ℝ=>radialWeight x.1) diskMeasure :=
      (by unfold radialWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>radialWeight x.1)).aemeasurable
    have V : AEMeasurable (fun x:ℝ×ℝ=>angularWeight x.1) diskMeasure :=
      (by unfold angularWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>angularWeight x.1)).aemeasurable
    unfold fullQuad quadratic
    exact (by fun_prop : AEMeasurable
      (fun x:ℝ×ℝ=>(radialWeight x.1*(p x+eps^2*r x)^2+angularWeight x.1*(q x+eps^2*s x)^2)/2)
      diskMeasure).aestronglyMeasurable
  · filter_upwards [ae_actual_depth] with x X
    have H:0≤radialWeight x.1:=div_nonneg (ang_pos X).le (sq_nonneg _)
    have V:0≤angularWeight x.1:=one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (ang_pos X).le)
    unfold fullQuad
    rw [Real.norm_of_nonneg (quadratic_nonneg (Ioo_subset_Icc_self X) _ _)]
    unfold quadratic
    nlinarith only [mul_nonneg H (sq_nonneg (p x-eps^2*r x)),mul_nonneg V (sq_nonneg (q x-eps^2*s x))]

theorem correction_quot_measurable {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure) (eps : ℝ):
    AEMeasurable (fullCorrectionQuot p q r s eps) diskMeasure := by
  have A : AEMeasurable (fun x:ℝ×ℝ=>ang x.1) diskMeasure:=
    (by unfold ang;fun_prop : Measurable (fun x:ℝ×ℝ=>ang x.1)).aemeasurable
  have B : AEMeasurable (fun x:ℝ×ℝ=>x.1) diskMeasure:=measurable_fst.aemeasurable
  unfold fullCorrectionQuot areaCorrectionQuot crossDensity quadratic gramRoot K radialWeight angularWeight
  fun_prop

theorem full_cross_integrable {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure) :
    Integrable (fullCross p q r s) diskMeasure := by
  have A : AEMeasurable (fullCross p q r s) diskMeasure:=by
    convert correction_quot_measurable P Q R S 0 using 1
    funext x;exact (correction_quot_zero _ _ _ _ _).symm
  apply (I.add J).mono' A.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X using quadratic_cross_bounds X (p x) (q x) (r x) (s x)

theorem full_correction_limit {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure) :
    Tendsto (fun eps:ℝ=>(correctedAreaDefect p q r s eps-fullAreaDefect p q eps)/eps^4)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫x,fullCross p q r s x ∂diskMeasure)) := by
  let F:=fullCorrectionQuot p q r s
  have H : Tendsto (fun eps:ℝ=>∫x,F eps x ∂diskMeasure) (𝓝 (0:ℝ))
      (𝓝 (∫x,fullCross p q r s x ∂diskMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F:=F) (fun x=>fullQuad p q x+2*fullQuad r s x)
    · exact Eventually.of_forall fun eps=>(correction_quot_measurable P Q R S eps).aestronglyMeasurable
    · have W : ∀ᶠ eps:ℝ in 𝓝 0,|eps|<1:=
        (isOpen_lt continuous_abs (continuous_const (y:=(1:ℝ)))).mem_nhds (show (0:ℝ)∈{x:ℝ | |x|<1} by norm_num)
      filter_upwards [W] with eps E
      filter_upwards [ae_actual_depth] with x X using correction_quot_bound X E.le (p x) (q x) (r x) (s x)
    · exact I.add (J.const_mul 2)
    · filter_upwards [ae_actual_depth] with x X
      have V:Continuous (fun eps=>F eps x):=correction_quot_cont X _ _ _ _
      have L:=V.continuousAt.tendsto (x:=(0:ℝ))
      change Tendsto _ _ (𝓝 (F 0 x)) at L
      rw [show F 0 x=fullCross p q r s x from correction_quot_zero _ _ _ _ _] at L
      exact L
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have O:eps≠0:=by simpa using E
  have D:correctedAreaDefect p q r s eps-fullAreaDefect p q eps=eps^4*(∫x,F eps x ∂diskMeasure):=by
    unfold correctedAreaDefect fullAreaDefect
    rw [←integral_sub (exact_full_area_integrable (corrected_quad_integrable P Q R S I J eps) eps)
      (exact_full_area_integrable I eps),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_actual_depth] with x X
    have L : eps*(p x+eps^2*r x)=eps*p x+eps^3*r x :=by ring
    have M : eps*(q x+eps^2*s x)=eps*q x+eps^3*s x :=by ring
    rw [L,M]; exact exact_area_correction X eps (p x) (q x) (r x) (s x)
  rw [D];field_simp [O]

#print axioms full_correction_limit
end AdS4CFT3.DiskQES.Harmonic
