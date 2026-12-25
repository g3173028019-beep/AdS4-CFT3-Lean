import AdS4CFT3.TwistedABJMActualEqualPhysicalEmpiricalMeasure
/-! # A genuine subsequential macroscopic limit for the real microscopic family

At fixed positive level choose a true controlled active equal-angle
saddle at each rank N=n+1. Its physical scaled empirical probability
measures form a tight set by the actual first-moment bound.
Prokhorov yields a probability-measure weakly convergent subsequence.
This does not identify a unique continuum profile or a pressure
coefficient; no such identification is smuggled into the premises.
-/
noncomputable section
open scoped Classical Topology ENNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open MeasureTheory Set Filter
variable {k:ℕ}

def actualEqualEmpiricalFamily(k:ℕ)(hk:0<k)(n:ℕ):ActualEqualPairedControlledSaddle (n+1) k:=
  Classical.choice (actual_equal_paired_controlled_saddle_exists hk (Nat.succ_pos n))

def actualEqualPhysicalProbFamily(k:ℕ)(hk:0<k)(n:ℕ):ProbabilityMeasure ℝ:=
  actualEqualScaledEmpiricalProbability (Nat.succ_pos n) (actualEqualEmpiricalFamily k hk n).x

theorem actual_equal_physical_measure_family_tight(hk:0<k):
    IsTightMeasureSet (range fun n:ℕ=>(actualEqualPhysicalProbFamily k hk n:Measure ℝ)):=by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε e0
  let C:=8*actualEqualEnergyCapConstant k/(k:ℝ)
  have C0:0<C:=by
    have h:=actual_equal_energy_cap_constant_pos k
    have k0:0<(k:ℝ):=by exact_mod_cast hk
    unfold C
    positivity
  by_cases E:ε=∞
  · exact ⟨Icc (0:ℝ) 0,isCompact_Icc,fun μ _=>by simp [E]⟩
  have δ0:0<ε.toReal:=ENNReal.toReal_pos e0.ne' E
  let R:=C/ε.toReal
  have r0:0<R:=div_pos C0 δ0
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩
  intro μ hμ
  obtain ⟨n,rfl⟩:=hμ
  have H:=actual_equal_empirical_probability_outer_bound (Nat.succ_pos n) hk
    (actualEqualEmpiricalFamily k hk n) r0
  have U:C/R=ε.toReal:=by
    unfold R
    field_simp [ne_of_gt C0,ne_of_gt δ0]
  change ((actualEqualPhysicalProbFamily k hk n:Measure ℝ) (Icc (-R) R)ᶜ).toReal≤C/R at H
  rw [U] at H
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) E).mp H

theorem actual_equal_physical_weak_subsequence(hk:0<k):
    ∃μ:ProbabilityMeasure ℝ,∃φ:ℕ→ℕ,StrictMono φ∧
      Tendsto (fun n=>actualEqualPhysicalProbFamily k hk (φ n)) atTop (𝓝 μ):=by
  let f:=actualEqualPhysicalProbFamily k hk
  have A:IsTightMeasureSet {((ν:ProbabilityMeasure ℝ):Measure ℝ)|ν∈range f}:=by
    convert actual_equal_physical_measure_family_tight hk using 1
    ext ν
    constructor
    · rintro ⟨μ,⟨n,E⟩,rfl⟩
      exact ⟨n,congrArg (fun v:ProbabilityMeasure ℝ=>(v:Measure ℝ)) E⟩
    · rintro ⟨n,rfl⟩
      exact ⟨f n,mem_range_self n,rfl⟩
  have K:=isCompact_closure_of_isTightMeasureSet A
  obtain ⟨μ,_,φ,M,T⟩:=K.tendsto_subseq (x:=f) (fun n=>subset_closure (mem_range_self n))
  exact ⟨μ,φ,M,T⟩

#print axioms actual_equal_physical_weak_subsequence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
