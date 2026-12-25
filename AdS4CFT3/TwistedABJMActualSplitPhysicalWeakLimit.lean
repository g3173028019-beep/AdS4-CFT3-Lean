import AdS4CFT3.TwistedABJMActualSplitPhysicalActiveCompactness
import AdS4CFT3.TwistedABJMActualEqualPhysicalNonatomicLimit
/-! # Actual arbitrary split physical empirical weak limits

The normalized empirical measures of the true translated all-rank
active split roots are tight and have atomless subsequential weak
limits. Both estimates are inherited from the real finite-rank
physical global saddle, not imposed as an extra continuum
density or angular regularity assumption.
-/
noncomputable section
open scoped Classical Topology ENNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open MeasureTheory Set Finset Filter
variable {N k:ℕ}

theorem actual_empirical_interval_from_count(hN:0<N)(x:ActualPairedRealPoint N)
    (a b:ℝ):
    ((actualEqualScaledEmpiricalProbability hN x:Measure ℝ) (Set.Icc a b)).toReal=
      ((actualEqualPhysicalInterval x (Real.sqrt (N:ℝ)*a) (Real.sqrt (N:ℝ)*b)).card:ℝ)/(N:ℝ):=by
  rw [actual_equal_empirical_probability_count hN x _ measurableSet_Icc]
  have s0:0<Real.sqrt (N:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hN)
  congr 1
  apply Nat.cast_inj.mpr
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_Icc,actualEqualPhysicalInterval,
    le_div_iff₀ s0,div_le_iff₀ s0,mul_comm]

theorem actual_empirical_tail_from_moment(hN:0<N)(x:ActualPairedRealPoint N)
    {C R:ℝ}(H:(∑i:Fin N,|x i|)≤C*(N:ℝ)*Real.sqrt (N:ℝ))(r0:0<R):
    ((actualEqualScaledEmpiricalProbability hN x:Measure ℝ) (Set.Icc (-R) R)ᶜ).toReal≤C/R:=by
  rw [actual_equal_empirical_probability_count hN x _ measurableSet_Icc.compl]
  let J:=univ.filter fun i:Fin N=>x i/Real.sqrt (N:ℝ)∈(Set.Icc (-R) R)ᶜ
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have A:(J.card:ℝ)*(R*Real.sqrt (N:ℝ))≤∑i:Fin N,|x i|:=calc
    _=(∑i∈J,R*Real.sqrt (N:ℝ)):=by simp [nsmul_eq_mul]
    _≤∑i∈J,|x i|:=by
      apply Finset.sum_le_sum
      intro i hi
      have Q:¬(-R≤x i/Real.sqrt (N:ℝ)∧x i/Real.sqrt (N:ℝ)≤R):=(mem_filter.mp hi).2
      have E:R < |x i/Real.sqrt (N:ℝ)| :=by
        by_contra h; exact Q (abs_le.mp (le_of_not_gt h))
      rw [abs_div,abs_of_pos s0,lt_div_iff₀ s0] at E
      exact E.le
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _=>abs_nonneg _)
  have B:=A.trans H
  rw [←mul_assoc] at B
  have L:=le_of_mul_le_mul_right B s0
  have Q:(J.card:ℝ)/(N:ℝ)≤C/R:=by rw [div_le_div_iff₀ n0 r0];linarith
  convert Q using 1
  congr 2
  apply congrArg Finset.card
  ext i
  simp only [J,mem_filter]

theorem actual_physical_empirical_generic_weak_subseq
    (x:(n:ℕ)→ActualPairedRealPoint (n+1)){C:ℝ}(c0:0<C)
    (H:∀n,(∑i:Fin (n+1),|x n i|)≤C*((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ)):
    ∃μ:ProbabilityMeasure ℝ,∃φ:ℕ→ℕ,StrictMono φ∧
      Tendsto (fun n=>actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n)) (x (φ n))) atTop (𝓝 μ):=by
  let f(n:ℕ):ProbabilityMeasure ℝ:=actualEqualScaledEmpiricalProbability (Nat.succ_pos n) (x n)
  have T:IsTightMeasureSet {((ν:ProbabilityMeasure ℝ):Measure ℝ)|ν∈range f}:=by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε e0
    by_cases E:ε=∞
    · exact ⟨Set.Icc (0:ℝ) 0,isCompact_Icc,fun μ _=>by simp [E]⟩
    have δ0:0<ε.toReal:=ENNReal.toReal_pos e0.ne' E
    let R:=C/ε.toReal
    have r0:0<R:=div_pos c0 δ0
    refine ⟨Set.Icc (-R) R,isCompact_Icc,?_⟩
    rintro μ ⟨ν,⟨n,rfl⟩,rfl⟩
    have B:=actual_empirical_tail_from_moment (Nat.succ_pos n) (x n) (H n) r0
    have U:C/R=ε.toReal:=by unfold R;field_simp [c0.ne',δ0.ne']
    rw [U] at B
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) E).mp B
  have K:=isCompact_closure_of_isTightMeasureSet T
  obtain ⟨μ,_,φ,M,L⟩:=K.tendsto_subseq (x:=f) (fun n=>subset_closure (mem_range_self n))
  exact ⟨μ,φ,M,L⟩

def actualSplitPhysicalFamily(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)(n:ℕ):
    ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitAngleCenter θ):=
  Classical.choice (actual_split_controlled_saddle_exists _ _ _ (actual_split_centered_parameters θ P Bal).1
    (actual_split_centered_parameters θ P Bal).2 hk (Nat.succ_pos n))

theorem actual_split_physical_active_weak_subseq(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    let S:=actualSplitPhysicalFamily k hk θ P Bal
    let x(n:ℕ):ActualPairedRealPoint (n+1):=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
    (∀n,ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ)
      (actualExpCartanLogPoint (actualSplitPairedCartan k (actualSplitAngleCenter θ) (x n) (S n).δ)))∧
    ∃μ:ProbabilityMeasure ℝ,∃φ:ℕ→ℕ,StrictMono φ∧
      Tendsto (fun n=>actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n)) (x (φ n))) atTop (𝓝 μ):=by
  dsimp only
  let S:=actualSplitPhysicalFamily k hk θ P Bal
  let x(n:ℕ):ActualPairedRealPoint (n+1):=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
  have Par:=actual_split_centered_parameters θ P Bal
  constructor
  · intro n
    exact actual_split_physical_active_of_saddle (Nat.succ_pos n) hk θ P Bal (S n)
  · let C:=12*Real.pi*actualSplitPhysicalCap k/
      ((k:ℝ)*actualSplitPhysicalMargin (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    have k0:0<(k:ℝ):=by exact_mod_cast hk
    have m0:=actual_split_physical_margin_pos Par.2
    have c0:0<C:=by unfold C;positivity [actual_split_physical_cap_pos k]
    exact actual_physical_empirical_generic_weak_subseq x c0
      (fun n=>actual_split_physical_radial_first_moment (Nat.succ_pos n) hk Par.1 Par.2 (S n))

#print axioms actual_split_physical_active_weak_subseq
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
