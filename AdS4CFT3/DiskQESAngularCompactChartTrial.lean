import AdS4CFT3.DiskQESAngularCompactPhaseTrial
import AdS4CFT3.DiskQESAngularCompactWeakTestAdmissibility
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Field.Periodic

/-!
# Arbitrary smooth compact radial, periodic angular chart tests are physical

The local distribution equation requires more than modal
trials. Every genuinely C² function on the two-dimensional
chart with radial support strictly inside the disk and
literal angular periodicity is a physical graph trial.
Its true radial and angular first derivatives are the
directional derivatives of the genuine chart function,
with actual finite quadratic energy by compact support.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance compactChartDiskFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def compactChartGraph (ψ : ℝ×ℝ→ℝ) (t φ : ℝ) := ψ (t,φ)
def compactChartPartialR (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ) := fderiv ℝ ψ x (1,0)
def compactChartPartialA (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ) := fderiv ℝ ψ x (0,1)

theorem compact_chart_radial_eq {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (t φ : ℝ):
    graphRadial (compactChartGraph ψ) t φ=compactChartPartialR ψ (t,φ) :=
  ((C.differentiable (by norm_num) (t,φ)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t φ))).deriv

theorem compact_chart_angular_eq {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (t φ : ℝ):
    graphAngular (compactChartGraph ψ) t φ=compactChartPartialA ψ (t,φ) :=
  ((C.differentiable (by norm_num) (t,φ)).hasFDerivAt.comp_hasDerivAt φ
    ((hasDerivAt_const φ t).prodMk (hasDerivAt_id' φ))).deriv

theorem compact_chart_partials_differentiable {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ):
    Differentiable ℝ (compactChartPartialR ψ) ∧ Differentiable ℝ (compactChartPartialA ψ) := by
  have D:Differentiable ℝ (fderiv ℝ ψ):=(C.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  exact ⟨D.clm_apply (differentiable_const _),D.clm_apply (differentiable_const _)⟩

theorem compact_chart_graph_jets {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ):
    InteriorGraphJets (compactChartGraph ψ) := by
  have D:=C.differentiable (by norm_num)
  have ⟨R,A⟩:=compact_chart_partials_differentiable C
  have I (φ : ℝ):Differentiable ℝ (fun t:ℝ=>(t,φ)):=differentiable_id.prodMk (differentiable_const _)
  have J (t : ℝ):Differentiable ℝ (fun φ:ℝ=>(t,φ)):=(differentiable_const _).prodMk differentiable_id
  constructor
  · intro t T φ;exact (D.comp (I φ)) t
  · intro t T φ;exact (D.comp (J t)) φ
  · intro t T φ;exact ((R.comp (I φ)) t).congr_of_eventuallyEq (Eventually.of_forall fun x=>compact_chart_radial_eq C x φ)
  · intro t T φ;exact ((A.comp (I φ)) t).congr_of_eventuallyEq (Eventually.of_forall fun x=>compact_chart_angular_eq C x φ)
  · intro t T φ;exact ((R.comp (J t)) φ).congr_of_eventuallyEq (Eventually.of_forall fun x=>compact_chart_radial_eq C t x)
  · intro t T φ;exact ((A.comp (J t)) φ).congr_of_eventuallyEq (Eventually.of_forall fun x=>compact_chart_angular_eq C t x)

theorem compact_chart_derivatives_outside {ψ : ℝ×ℝ→ℝ} {a b t φ : ℝ}
    (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (T : t∉Icc a b):
    graphRadial (compactChartGraph ψ) t φ=0 ∧ graphAngular (compactChartGraph ψ) t φ=0 := by
  constructor
  · have E:(fun z=>compactChartGraph ψ z φ)=ᶠ[𝓝 t] fun _=>0:=by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds T] with z Z
      exact K (z,φ) Z
    unfold graphRadial;rw [E.deriv_eq,deriv_const]
  · have E:compactChartGraph ψ t=fun _=>0:=funext fun z=>K (t,z) T
    unfold graphAngular;rw [E,deriv_const]

theorem compact_chart_quad_integrable {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    Integrable (fullQuad (measuredGraphR (compactChartGraph ψ)) (measuredGraphA (compactChartGraph ψ))) diskMeasure := by
  let Q:=fullQuad (compactChartPartialR ψ) (compactChartPartialA ψ)
  have ⟨D,E⟩:=compact_chart_partials_differentiable C
  have R:=D.continuous
  have U:=E.continuous
  let S:=Icc a b ×ˢ Icc (0:ℝ) (2*π)
  have F:ContinuousOn Q S:=by
    have T:∀x∈S,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A.trans_le X.1.1,X.1.2.trans_lt B⟩
    unfold Q fullQuad quadratic
    have P:ContinuousOn (fun x:ℝ×ℝ=>radialWeight x.1) S:=by
      intro x X;exact ((jacobi_radial_weight_d (T x X)).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
    have W:ContinuousOn (fun x:ℝ×ℝ=>angularWeight x.1) S:=by
      intro x X
      have L:ContinuousAt angularWeight x.1:=by
        unfold angularWeight ang
        fun_prop (disch:=exact (mul_pos (sq_pos_of_pos (T x X).1) (Renyi.Disk.gap (T x X).1.le (T x X).2)).ne')
      exact (L.comp continuous_fst.continuousAt).continuousWithinAt
    exact ((P.mul (R.continuousOn.pow 2)).add (W.mul (U.continuousOn.pow 2))).div_const 2
  have I:IntegrableOn Q S diskMeasure:=F.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have J:Integrable (S.indicator Q) diskMeasure:=(integrable_indicator_iff (s:=S) (measurableSet_Icc.prod measurableSet_Icc)).2 I
  apply J.congr
  filter_upwards [ae_actual_angular_chart] with x X
  by_cases T:x.1∈Icc a b
  · rw [Set.indicator_of_mem (s:=S) ⟨T,Ioc_subset_Icc_self X⟩]
    unfold Q fullQuad measuredGraphR measuredGraphA
    rw [compact_chart_radial_eq C,compact_chart_angular_eq C]
  · rw [Set.indicator_of_notMem (s:=S) (fun (Y:x∈S)=>T Y.1)]
    have ⟨V,W⟩:=compact_chart_derivatives_outside K (φ:=x.2) T
    unfold fullQuad measuredGraphR measuredGraphA quadratic
    rw [V,W];ring

theorem compact_chart_uv_cubic {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) {a b : ℝ} (A : 0<a)
    (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ∃c≥0,∀t∈Icc (0:ℝ) 1,∀φ,|compactChartGraph ψ t φ|≤c*t^3 := by
  obtain ⟨c,c0,L⟩:=continuous_test_chart_bound C.continuous
  have F:∀t∈Icc (0:ℝ) 1,∀φ,|compactChartGraph ψ t φ|≤c:=by
    intro t T φ
    obtain ⟨y,Y,E⟩:=Function.Periodic.exists_mem_Ico₀ (P t) two_pi_pos φ
    rw [E];exact L (t,y) T (Ico_subset_Icc_self Y)
  refine ⟨c/a^3,div_nonneg c0 (pow_nonneg A.le _),?_⟩
  intro t T φ
  by_cases X:t∈Icc a b
  · calc
      _≤c:=F t T φ
      _=c/a^3*a^3:=by field_simp [A.ne']
      _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.le X.1 3) (div_nonneg c0 (pow_nonneg A.le _))
  · unfold compactChartGraph
    rw [K (t,φ) X,abs_zero]
    exact mul_nonneg (div_nonneg c0 (pow_nonneg A.le _)) (pow_nonneg T.1 _)

theorem compact_chart_trial_physical {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) {a b : ℝ} (A : 0<a) (B : b<1)
    (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    PhysicalFiniteGraph (compactChartGraph ψ) := by
  have R:measuredGraphR (compactChartGraph ψ)=compactChartPartialR ψ:=by funext x;exact compact_chart_radial_eq C x.1 x.2
  have W:measuredGraphA (compactChartGraph ψ)=compactChartPartialA ψ:=by funext x;exact compact_chart_angular_eq C x.1 x.2
  have ⟨D,E⟩:=compact_chart_partials_differentiable C
  exact ⟨compact_chart_graph_jets C,C.continuous.measurable,R.symm ▸ D.continuous.measurable.aemeasurable,
    W.symm ▸ E.continuous.measurable.aemeasurable,compact_chart_quad_integrable C A B K,compact_chart_uv_cubic C P A K⟩

#print axioms compact_chart_trial_physical
end AdS4CFT3.DiskQES.Angular
