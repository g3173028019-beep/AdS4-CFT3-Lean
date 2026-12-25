import AdS4CFT3.TwistedABJMActualEqualPhysicalContinuumExistence
import Mathlib.MeasureTheory.Measure.Prokhorov
/-! # True empirical probability measure of scaled microscopic roots

Each physical root is given precisely mass 1/N at x_i/sqrt N.
The finite count formula is literal, so previous concentration
inequalities yield uniform genuine probability-measure tightness,
rather than merely a claim about formal continuum densities.
-/
noncomputable section
open scoped Classical Topology ENNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open MeasureTheory Set Filter Finset
variable {N k:ℕ}

def actualEqualScaledEmpiricalMeasure(x:ActualPairedRealPoint N):Measure ℝ:=
  (N:ℝ≥0∞)⁻¹ • Measure.sum (fun i:Fin N=>Measure.dirac (x i/Real.sqrt (N:ℝ)))

theorem actual_equal_empirical_measure_count(x:ActualPairedRealPoint N)(B:Set ℝ)(MB:MeasurableSet B):
    actualEqualScaledEmpiricalMeasure x B=
      (N:ℝ≥0∞)⁻¹*((univ.filter fun i:Fin N=>x i/Real.sqrt (N:ℝ)∈B).card:ℝ≥0∞):=by
  unfold actualEqualScaledEmpiricalMeasure
  rw [Measure.smul_apply,Measure.sum_apply _ MB,tsum_fintype]
  congr 1
  simp_rw [Measure.dirac_apply' _ MB,Set.indicator_apply]
  rw [←Finset.sum_filter]
  simp [nsmul_eq_mul]

def actualEqualScaledEmpiricalProbability(hN:0<N)(x:ActualPairedRealPoint N):ProbabilityMeasure ℝ where
  val:=actualEqualScaledEmpiricalMeasure x
  property:=⟨by
    rw [actual_equal_empirical_measure_count x Set.univ MeasurableSet.univ]
    have E:(N:ℝ≥0∞)≠0:=by exact_mod_cast hN.ne'
    simp [Set.mem_univ,ENNReal.inv_mul_cancel,E]⟩

theorem actual_equal_empirical_probability_count(hN:0<N)(x:ActualPairedRealPoint N)(B:Set ℝ)(MB:MeasurableSet B):
    ((actualEqualScaledEmpiricalProbability hN x:Measure ℝ) B).toReal=
      ((univ.filter fun i:Fin N=>x i/Real.sqrt (N:ℝ)∈B).card:ℝ)/(N:ℝ):=by
  change (actualEqualScaledEmpiricalMeasure x B).toReal=_
  rw [actual_equal_empirical_measure_count x B MB,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  ring

theorem actual_equal_empirical_probability_outer_bound(hN:0<N)(hk:0<k)
    (S:ActualEqualPairedControlledSaddle N k){R:ℝ}(r0:0<R):
    ((actualEqualScaledEmpiricalProbability hN S.x:Measure ℝ) (Icc (-R) R)ᶜ).toReal≤
      (8*actualEqualEnergyCapConstant k/(k:ℝ))/R:=by
  rw [actual_equal_empirical_probability_count hN S.x _ measurableSet_Icc.compl]
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have I:(univ.filter fun i:Fin N=>S.x i/Real.sqrt (N:ℝ)∈(Icc (-R) R)ᶜ)⊆
      actualEqualPhysicalOuterLabels S.x R:=by
    intro i hi
    have H:¬ (-R≤S.x i/Real.sqrt (N:ℝ)∧S.x i/Real.sqrt (N:ℝ)≤R):=(mem_filter.mp hi).2
    have C:R < |S.x i/Real.sqrt (N:ℝ)| := by
      by_contra h
      exact H (abs_le.mp (le_of_not_gt h))
    rw [abs_div,abs_of_pos s0,lt_div_iff₀ s0] at C
    exact mem_filter.mpr ⟨mem_univ _,C.le⟩
  have J:((univ.filter fun i:Fin N=>S.x i/Real.sqrt (N:ℝ)∈(Icc (-R) R)ᶜ).card:ℝ)≤
      ((actualEqualPhysicalOuterLabels S.x R).card:ℝ):=by exact_mod_cast Finset.card_le_card I
  convert (div_le_div_of_nonneg_right J n0.le).trans (actual_equal_physical_scaled_tail_mass hN hk S r0) using 1
  congr 2
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]

theorem actual_equal_empirical_probability_interval_bound(hN:0<N)
    (S:ActualEqualPairedControlledSaddle N k){a b:ℝ}(H:a≤b):
    (((actualEqualScaledEmpiricalProbability hN S.x:Measure ℝ) (Icc a b)).toReal)^2≤
      (actualEqualEnergyCapConstant k/actualEqualCentralPhaseDefect 2)*(b-a+2/Real.sqrt (N:ℝ)):=by
  rw [actual_equal_empirical_probability_count hN S.x _ measurableSet_Icc]
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have E:(univ.filter fun i:Fin N=>S.x i/Real.sqrt (N:ℝ)∈Icc a b)=
      actualEqualPhysicalInterval S.x (Real.sqrt (N:ℝ)*a) (Real.sqrt (N:ℝ)*b):=by
    ext i
    simp only [mem_filter,Finset.mem_univ,true_and,Set.mem_Icc,actualEqualPhysicalInterval,
      le_div_iff₀ s0,div_le_iff₀ s0,mul_comm]
  have F:=congrArg Finset.card E
  convert actual_equal_physical_scaled_interval_mass hN S H using 2
  congr 1
  apply Nat.cast_inj.mpr
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,Finset.mem_univ,true_and,Set.mem_Icc,actualEqualPhysicalInterval,
    le_div_iff₀ s0,div_le_iff₀ s0,mul_comm]

#print axioms actual_equal_empirical_probability_outer_bound
#print axioms actual_equal_empirical_probability_interval_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
