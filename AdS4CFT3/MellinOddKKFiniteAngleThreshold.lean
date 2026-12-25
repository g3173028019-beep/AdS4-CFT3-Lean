import AdS4CFT3.MellinOddKKFiniteAngleSeparation
import AdS4CFT3.MellinOddKKFiniteAngleAtoms
import AdS4CFT3.MellinMixedKKSixMomentAngularEnvelope
/-!
# Which finite CFT shell scans admit a positive angular measure?

For the specified mixed estimator the answer is exact: estimating
shells m,2m,4m with m≥5 admits a probability law on the physical
angular interval iff m≥354. Below the transition a nonnegative quintic
has negative expectation. Above it we construct an explicit
six-atom Borel measure from the same six measured numbers. This is a
finite-radius *representability* threshold, not a dynamical transition
in ABJM and not a claim that the selected measure is the 11D law.
-/
namespace AdS4CFT3.MellinOddKKFiniteAngleThreshold
open MeasureTheory Set Finset Real
open MellinOddKKFiniteAngleCoordinates (curve)
open MellinOddKKFiniteAngleAtoms (node weight restore unit positive)
open MellinOddKKFiniteAngleSeparation (w polynomial witness)
open MellinOddKKFifthEdgeForecast (Certified)
open MellinOddKKFifthShellInputs (data)
open MellinMixedKKSixMomentAngularEnvelope (Supported powers)
noncomputable section

def model (m:ℕ) (μ:Measure ℝ):Prop:=IsProbabilityMeasure μ ∧ Supported id μ ∧
    ∀j:Fin 6,(∫u,u^j.val ∂μ)=data m j

def atoms (m:ℕ):Measure (Fin 6):=
  ∑i:Fin 6,ENNReal.ofReal ((weight m i:ℚ):ℝ) • Measure.dirac i

def angle (i:Fin 6):ℝ:=node i
def law (m:ℕ):Measure ℝ:=(atoms m).map angle

theorem atom_probability {m:ℕ} (hm:354≤m):IsProbabilityMeasure (atoms m) :=by
  constructor;unfold atoms;rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  have h (i:Fin 6):0≤((weight m i:ℚ):ℝ):=by exact_mod_cast (positive (by exact_mod_cast hm) i).le
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>h i),←Rat.cast_sum,unit,Rat.cast_one,ENNReal.ofReal_one]

theorem integrate {m:ℕ} (hm:354≤m) (f:Fin 6→ℝ):
    (∫i,f i ∂atoms m)=∑i:Fin 6,(weight m i:ℝ)*f i :=by
  unfold atoms
  have h (i:Fin 6):Integrable f (ENNReal.ofReal ((weight m i:ℚ):ℝ) • Measure.dirac i):=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure (fun i _=>h i)]
  apply sum_congr rfl;intro i _
  have p:0≤((weight m i:ℚ):ℝ):=by exact_mod_cast (positive (by exact_mod_cast hm) i).le
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal p];rfl

theorem inside (i:Fin 6):angle i∈Icc (1/2:ℝ) 1 :=by
  fin_cases i <;> norm_num [angle,node,Set.mem_Icc]

theorem recovered (proof:Certified) {m:ℕ} (hm:354≤m):model m (law m) :=by
  letI:=atom_probability hm
  have A:Measurable angle:=measurable_of_countable _
  refine ⟨(Measure.isProbabilityMeasure_map_iff A.aemeasurable).mpr inferInstance,?_,?_⟩
  · exact (ae_map_iff A.aemeasurable measurableSet_Icc).2 (.of_forall inside)
  · intro j;unfold law;rw [integral_map (f:=fun u:ℝ=>u^j.val) A.aemeasurable (by fun_prop),integrate hm]
    rw [MellinOddKKFiniteAngleCoordinates.physical proof (by omega) j]
    unfold angle
    exact_mod_cast restore (m:ℚ) j

theorem obstructed (proof:Certified) {m:ℕ} (lo:5≤m) (hi:m<354) (μ:Measure ℝ):¬model m μ :=by
  rintro ⟨P,S,H⟩
  letI:=P
  have B:0≤∫u,polynomial u ∂μ:=integral_nonneg_of_ae (S.mono fun _ h=>MellinOddKKFiniteAngleSeparation.nonnegative h.2)
  have C:(∫u,polynomial u ∂μ)=(witness (m:ℚ):ℝ) :=by
    simp_rw [MellinOddKKFiniteAngleSeparation.expansion]
    have I (j:Fin 6):Integrable (fun t:ℝ=>(w j:ℝ)*t^j.val) μ:=
      (powers measurable_id S j.val).const_mul (w j:ℝ)
    rw [integral_finsetSum Finset.univ (fun j _=>I j)]
    simp only [integral_const_mul,H,MellinOddKKFiniteAngleCoordinates.physical proof lo,witness]
    push_cast;rfl
  rw [C] at B
  have z:=MellinOddKKFiniteAngleSeparation.negative (m:=(m:ℚ)) (by exact_mod_cast lo)
    (by exact_mod_cast (show m≤353 by omega))
  exact (show (witness (m:ℚ):ℝ)<0 by exact_mod_cast z).not_ge B

theorem feasible_iff (proof:Certified) {m:ℕ} (hm:5≤m):(∃μ:Measure ℝ,model m μ) ↔ 354≤m :=by
  refine ⟨?_,fun h=>⟨law m,recovered proof h⟩⟩
  rintro ⟨μ,H⟩;by_contra! too_small
  exact obstructed proof hm too_small μ H

#print axioms feasible_iff
end
end AdS4CFT3.MellinOddKKFiniteAngleThreshold
