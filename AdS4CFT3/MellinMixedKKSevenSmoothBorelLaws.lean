import AdS4CFT3.MellinMixedKKInvisibleSevenMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!
# Mutually absolutely continuous angular alternatives on the same support

The seven indistinguishable optical moments cannot even distinguish
between strictly positive smooth changes of the polar input measure.
In particular, their ambiguity survives when all candidate Borel laws
must have exactly the same null sets as the true angular distribution.
This differs from an earlier discrete-versus-continuous example.
-/
namespace AdS4CFT3.MellinMixedKKSevenSmoothBorelLaws
open MeasureTheory Set Filter
open scoped Interval ENNReal
open MellinMixedKKSeventhAngularMode (density density_continuous density_nonneg uniformly_positive)
open MellinMixedKKInvisibleSevenMoments (u coordMoment mass distinguished silent)
noncomputable section
def base : Measure ℝ := volume.restrict (Ioc 0 1)
def weight (s t:ℝ) : ℝ≥0∞ := ENNReal.ofReal (density s t)
def polar (s:ℝ) : Measure ℝ := base.withDensity (weight s)
def law (s:ℝ) : Measure ℝ := (polar s).map u
theorem measurable_u : Measurable u :=by unfold u;fun_prop
theorem measurable_weight (s:ℝ) : Measurable (weight s) :=
  ENNReal.measurable_ofReal.comp (density_continuous s).measurable
theorem inside : ∀ᵐt∂base,t∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
theorem polar_read {s:ℝ} (small:|s|≤1) (f:ℝ→ℝ) :
    (∫t,f t ∂polar s)=∫t in (0:ℝ)..1,density s t*f t := by
  rw [polar,integral_withDensity_eq_integral_toReal_smul (measurable_weight s)
    (.of_forall fun _=>ENNReal.ofReal_lt_top),intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [inside] with t ht
  rw [weight,ENNReal.toReal_ofReal (density_nonneg small ht.1.le ht.2),smul_eq_mul]
theorem polar_probability {s:ℝ} (small:|s|≤1) : IsProbabilityMeasure (polar s) := by
  have P:=polar_read small (fun _=>1)
  simp only [mul_one,integral_const,smul_eq_mul, mass] at P
  change ((polar s) univ).toReal=1 at P
  have nt:(polar s) univ ≠ ⊤ := by intro ht;rw [ht] at P;norm_num at P
  constructor
  rw [←ENNReal.ofReal_toReal nt,P,ENNReal.ofReal_one]
theorem probability {s:ℝ} (hs:|s|≤1) : IsProbabilityMeasure (law s) := by
  exact (Measure.isProbabilityMeasure_map_iff (μ:=polar s) measurable_u.aemeasurable).2 (polar_probability hs)
theorem observe {s:ℝ} (hs:|s|≤1) {f:ℝ→ℝ} (mf:Measurable f) :
    (∫x,f x ∂law s)=∫t in (0:ℝ)..1,density s t*f (u t) := by
  rw [law,integral_map measurable_u.aemeasurable mf.aestronglyMeasurable,polar_read hs]
theorem moment {s:ℝ} (hs:|s|≤1) (n:ℕ) : (∫x,x^n ∂law s)=coordMoment s n :=
  observe hs (by fun_prop)
theorem invisible {s t:ℝ} (hs:|s|≤1) (ht:|t|≤1) {n:ℕ} (hn:n≤6) :
    (∫x,x^n ∂law s)=(∫x,x^n ∂law t) := by
  rw [moment hs,moment ht,silent hn s,silent hn t]
theorem distinct {s t:ℝ} (hs:|s|≤1) (ht:|t|≤1) (diff:s≠t) : law s ≠ law t := by
  intro eq
  apply distinguished diff
  rw [←moment hs,←moment ht,eq]
theorem dominated (s:ℝ) : polar s ≪ base :=withDensity_absolutelyContinuous _ _
theorem dominates {s:ℝ} (hs:|s|<1) : base ≪ polar s := by
  apply withDensity_absolutelyContinuous' (measurable_weight s).aemeasurable
  filter_upwards [inside] with t ht
  apply ENNReal.ofReal_ne_zero_iff.mpr
  exact lt_of_lt_of_le (uniformly_positive hs ht.1.le ht.2).1 (uniformly_positive hs ht.1.le ht.2).2
theorem equivalent {s t:ℝ} (hs:|s|<1) (ht:|t|<1) :
    law s ≪ law t ∧ law t ≪ law s := by
  exact ⟨((dominated s).trans (dominates ht)).map measurable_u,
    ((dominated t).trans (dominates hs)).map measurable_u⟩
#print axioms distinct
#print axioms equivalent
end
end AdS4CFT3.MellinMixedKKSevenSmoothBorelLaws
