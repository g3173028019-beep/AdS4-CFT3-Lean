import AdS4CFT3.DiskQESAngularWeakFourierHeightMoments
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Almost-everywhere angular Fourier differentiation of the physical correction

The global measured height and unweighted angular gradient
are L² on the finite disk chart. Their real scalar mode
moments are therefore honestly integrable, not just formal
distribution coefficients. The already checked full-period
test equation and Mathlib's distribution fundamental lemma
give the actual almost-everywhere relation between these
moments. This is needed to transfer the physical weighted
angular energy of the weak graph to its classical mode
representative.
-/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped ContDiff Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_global_cos_moment_integrable {z : ℝ×ℝ→ℝ}
    (I : MemLp z 2 diskMeasure) (q : ℕ) (β : ℝ):
    IntegrableOn (weakPointwiseCosMoment z q β) (Ioo (0:ℝ) 1) volume := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioc (0:ℝ) (2*π))
  letI : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance
  have I0:Integrable z diskMeasure:=I.integrable (by norm_num)
  have C:Continuous (fun x:ℝ×ℝ=>cos ((q:ℝ)*x.2+β)):=by fun_prop
  have J:Integrable (fun x=>z x*cos ((q:ℝ)*x.2+β)) diskMeasure:=by
    apply I0.norm.mono'
    · exact I0.aestronglyMeasurable.mul C.aestronglyMeasurable
    · exact ae_of_all _ fun x=>by
        rw [norm_mul,Real.norm_eq_abs (cos _)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg (z x))
  have J0:Integrable (fun x=>z x*cos ((q:ℝ)*x.2+β)) (μ.prod ν):=J
  exact J0.integral_prod_left

theorem actual_global_sin_moment_eq_cos (z : ℝ×ℝ→ℝ) (q : ℕ) (β : ℝ):
    weakPointwiseSinMoment z q β=weakPointwiseCosMoment z q (β-π/2) := by
  funext t
  unfold weakPointwiseSinMoment weakPointwiseCosMoment
  congr 1
  funext φ
  rw [←cos_sub_pi_div_two,show (q:ℝ)*φ+β-π/2=(q:ℝ)*φ+(β-π/2) by ring]

theorem actual_periodic_angular_moment_ae {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈periodicPhysicalClosure H P) (q : ℕ) (β : ℝ):
    let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
    ∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),
      weakPointwiseSinMoment (weakUnweightedA u) q β t=-(q:ℝ)*weakPointwiseCosMoment z q β t := by
  dsimp only
  let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
  let f:=fun t=>(q:ℝ)*weakPointwiseCosMoment z q β t+weakPointwiseSinMoment (weakUnweightedA u) q β t
  have I:IntegrableOn (weakPointwiseCosMoment z q β) (Ioo (0:ℝ) 1) volume:=
    actual_global_cos_moment_integrable (Lp.memLp z) q β
  have J:IntegrableOn (weakPointwiseSinMoment (weakUnweightedA u) q β) (Ioo (0:ℝ) 1) volume:=by
    rw [actual_global_sin_moment_eq_cos]
    exact actual_global_cos_moment_integrable (weak_unweighted_angular_global_memLp u) q (β-π/2)
  have IJ:IntegrableOn f (Ioo (0:ℝ) 1) volume:=(I.const_mul _).add J
  have L:∀ᵐt ∂volume,t∈Ioo (0:ℝ) 1→f t=0:=by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero IJ.locallyIntegrableOn
    intro η E K T
    have Z:∀x∉Ioo (0:ℝ) 1,η x • f x=0:=fun x X=>by
      have Y:η x=0:=notMem_support.mp (fun Y=>X (T (subset_closure Y)))
      rw [Y,zero_smul]
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero Z]
    exact actual_periodic_height_angular_moment_test H P U E.continuous q β
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [L] with t T X
  have V:=T X
  unfold f at V
  linarith only [V]

#print axioms actual_periodic_angular_moment_ae
end AdS4CFT3.DiskQES.Angular
