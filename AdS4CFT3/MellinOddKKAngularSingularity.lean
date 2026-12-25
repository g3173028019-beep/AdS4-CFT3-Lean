import AdS4CFT3.MellinOddKKFiniteAngleThreshold
import AdS4CFT3.MellinMixedKKFullAngleCriterion
import AdS4CFT3.MellinOddKKSixthEdgeForecast
/-!
# Finite radial readout and continuum angular non-identifiability

The explicitly reconstructed six-angle models converge on every
measurable angular observable (there are only six fixed outcomes).
They match all six measured coefficients in the limit, but their first
unfitted moment differs from the true 11D value by a nonzero rational
number. As measures of the underlying angle they can even be mutually
singular with the continuous optical law, despite the accurate KK
charge detectors. The underlying angle and the observed charge fraction
are distinct random variables.
-/
namespace AdS4CFT3.MellinOddKKAngularSingularity
open MeasureTheory Set Finset Real Filter
open scoped Topology
open MellinOddKKFifthEdgeForecast (Certified)
open MellinOddKKFiniteAngleAtoms (node inverse weight)
open MellinOddKKFiniteAngleThreshold (atoms angle law integrate)
open MellinMixedKKFullAngleCriterion (bulk coef)
open MellinMixedKKSixMomentOpticalLaw (angles)
open MellinMixedKKOpticalMoments (coord coord_cont)
open MellinMixedKKSixMomentHermite (moments)
noncomputable section

def limWeight (i:Fin 6):ℝ:=∑j:Fin 6,(inverse i j:ℝ)*moments j
def fixed:Fin 6→ℚ:=![808/5775,233953175377/790862895900,2367/8855,5250987/46515755,515000/3389463,4503/140140]
def sample (f:ℝ→ℝ):ℝ:=∑i:Fin 6,limWeight i*f (angle i)

theorem weights (i:Fin 6):limWeight i=(fixed i:ℝ) :=by
  fin_cases i <;> norm_num [limWeight,fixed,inverse,moments,Fin.sum_univ_succ]

theorem converged (proof:Certified) (i:Fin 6):
    Tendsto (fun m:ℕ=>(weight m i:ℝ)) atTop (𝓝 (limWeight i)) :=by
  have H:Tendsto (fun m=>∑j:Fin 6,(inverse i j:ℝ)*MellinOddKKFifthShellInputs.data m j)
      atTop (𝓝 (limWeight i)):=by
    apply tendsto_finsetSum;intro j _
    exact (MellinOddKKFifthShellInputs.limits proof j (by omega)).const_mul _
  apply H.congr'
  filter_upwards [eventually_ge_atTop (5:ℕ)] with m hm
  unfold weight;push_cast
  simp only [MellinOddKKFiniteAngleCoordinates.physical proof hm]

theorem limit_signal (proof:Certified) {f:ℝ→ℝ} (hf:Measurable f):
    Tendsto (fun m:ℕ=>∫u,f u ∂law m) atTop (𝓝 (sample f)) :=by
  have H:Tendsto (fun m:ℕ=>∑i:Fin 6,(weight m i:ℝ)*f (angle i)) atTop (𝓝 (sample f)) :=by
    apply tendsto_finsetSum;intro i _;exact (converged proof i).mul_const _
  apply H.congr'
  filter_upwards [eventually_ge_atTop (354:ℕ)] with m hm
  unfold law;rw [integral_map (measurable_of_countable angle).aemeasurable hf.aestronglyMeasurable,integrate hm]

theorem beyond_six:sample (fun u=>u^6)-coef bulk 6=3149/5193238050 :=by
  rw [MellinMixedKKFullAngleCriterion.bulk_edge,MellinOddKKSixthEdgeForecast.sixth_bulk]
  norm_num [sample,weights,fixed,angle,node,Fin.sum_univ_succ]

theorem angular_test (proof:Certified):
    Tendsto (fun m:ℕ=>(∫u,u^6 ∂law m)-coef bulk 6) atTop (𝓝 (3149/5193238050)) :=by
  rw [←beyond_six]
  exact (limit_signal proof (f:=fun u=>u^6) (by fun_prop)).sub_const _

/-- The set containing all six reconstructed angles carries no optical
mass. Proving the statement for all points removes any dependence on
the rational form of these particular nodes. -/
theorem bulk_no_atom (u:ℝ):bulk {u}=0 :=by
  unfold bulk angles
  rw [Measure.map_apply coord_cont.measurable (measurableSet_singleton u),
    Measure.restrict_apply (coord_cont.measurable (measurableSet_singleton u))]
  have S:Set.Subsingleton (coord ⁻¹' {u} ∩ Ioc (0:ℝ) 1):=by
    intro x X y Y
    have a:coord x=u:=X.1
    have b:coord y=u:=Y.1
    have X0:=X.2.1
    have Y0:=Y.2.1
    unfold coord at a b
    have sq:x^2=y^2:=by linarith only [a,b]
    have q: (x-y)*(x+y)=0:=by nlinarith only [sq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right (show x+y≠0 by positivity))
  exact S.finite.measure_zero volume

def mesh:Set ℝ:=Set.range angle

theorem optical_zero:bulk mesh=0 :=by
  letI : NullSingletonClass bulk:=⟨bulk_no_atom⟩
  exact (Set.finite_range angle).measure_zero bulk

theorem empirical_one {m:ℕ} (hm:354≤m):law m mesh=1 :=by
  letI:=MellinOddKKFiniteAngleThreshold.atom_probability hm
  letI:IsProbabilityMeasure (law m):=(Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable angle).aemeasurable).2 inferInstance
  have A:∀ᵐu∂law m,u∈mesh:=(ae_map_iff (measurable_of_countable angle).aemeasurable
    (Set.finite_range angle).measurableSet).2 (.of_forall (fun i=>⟨i,rfl⟩))
  have E:mesh=ᵐ[law m] (Set.univ:Set ℝ):=by
    filter_upwards [A] with u hu
    exact ⟨fun _=>Set.mem_univ _,fun _=>hu⟩
  rw [measure_congr E,measure_univ]

#print axioms angular_test
#print axioms empirical_one
end
end AdS4CFT3.MellinOddKKAngularSingularity
