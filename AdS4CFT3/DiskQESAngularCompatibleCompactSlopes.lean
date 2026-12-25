import AdS4CFT3.DiskQESAngularExactNonradialFluxInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Construct an actual periodic physical graph from compatible nonradial inverse slopes
For supplied compact-interior radial and angular slope
fields R,A, the genuine integrability condition is
∂φ R=∂t A, with A=0 below their common support. Define the
actual anchored graph by integrating R in the physical
radial coordinate. Differentiation under its true finite
radial integral and the actual curl condition prove that
its angular derivative is A. Thus both physical slopes
are genuinely realized; this is not a formal pair of
independent gradient components. Bounds and regularity
refer explicitly to the given slope fields.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

structure CompatibleCompactPhysicalSlopes (a b : ℝ) (R A : ℝ→ℝ→ℝ):Prop where
  rimPos : 0<a
  order : a<b
  axisLt : b<1
  radialContinuous : Continuous (fun x:ℝ×ℝ=>R x.1 x.2)
  angularContinuous : Continuous (fun x:ℝ×ℝ=>A x.1 x.2)
  radialRadial : ∀t φ,DifferentiableAt ℝ (fun s=>R s φ) t
  radialAngular : ∀t φ,DifferentiableAt ℝ (R t) φ
  angularRadial : ∀t φ,DifferentiableAt ℝ (fun s=>A s φ) t
  angularAngular : ∀t φ,DifferentiableAt ℝ (A t) φ
  curl : ∀t φ,deriv (R t) φ=deriv (fun s=>A s φ) t
  angularRadialContinuous : ∀φ,Continuous (fun t=>deriv (fun s=>A s φ) t)
  radialPeriodic : ∀t φ,R t (φ+2*π)=R t φ
  radialSupport : ∀t∉Ioo a b,∀φ,R t φ=0
  angularSupport : ∀t∉Ioo a b,∀φ,A t φ=0
  radialBound : ∃C≥0,∀t φ,‖R t φ‖≤C
  curlBound : ∃C≥0,∀t φ,‖deriv (R t) φ‖≤C

def compactCompatibleSlopeGraph (a : ℝ) (R : ℝ→ℝ→ℝ) (t φ : ℝ):ℝ :=
  ∫s in a..t,R s φ

theorem compact_compatible_graph_continuous {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A):
    Continuous (fun x:ℝ×ℝ=>compactCompatibleSlopeGraph a R x.1 x.2) := by
  unfold compactCompatibleSlopeGraph
  have C:Continuous (fun x:(ℝ×ℝ)×ℝ=>R x.2 x.1.2):=
    S.radialContinuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ:=volume) C continuous_fst

theorem compact_compatible_graph_below_rim {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A) {t : ℝ} (T : t≤a) (φ : ℝ):
    compactCompatibleSlopeGraph a R t φ=0 := by
  unfold compactCompatibleSlopeGraph
  have E:(∫s in a..t,R s φ)=(∫s in a..t,(0:ℝ)):=by
    apply intervalIntegral.integral_congr
    intro s X
    rw [uIcc_of_ge T] at X
    exact S.radialSupport s (fun K=>(not_lt_of_ge X.2) K.1) φ
  rw [E,intervalIntegral.integral_zero]

theorem compact_compatible_graph_radial_derivative {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A) (t φ : ℝ):
    HasDerivAt (fun s=>compactCompatibleSlopeGraph a R s φ) (R t φ) t := by
  have C:Continuous (fun s:ℝ=>R s φ):=
    S.radialContinuous.comp (continuous_id.prodMk continuous_const)
  unfold compactCompatibleSlopeGraph
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

theorem compact_compatible_graph_angular_derivative {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A) (t φ : ℝ):
    HasDerivAt (compactCompatibleSlopeGraph a R t) (A t φ) φ := by
  by_cases T:t≤a
  · have E:compactCompatibleSlopeGraph a R t=fun _=>0:=
      funext (compact_compatible_graph_below_rim S T)
    rw [E,S.angularSupport t (fun K=>(not_lt_of_ge T) K.1) φ]
    exact hasDerivAt_const _ _
  · have T0:a≤t:=(lt_of_not_ge T).le
    let μ:=volume.restrict (Ioc a t)
    let F:=fun θ s=>R s θ
    let V:=fun θ s=>deriv (R s) θ
    obtain ⟨m,M0,M⟩:=S.curlBound
    have FC:∀θ:ℝ,Continuous (F θ):=fun θ=>S.radialContinuous.comp (continuous_id.prodMk continuous_const)
    have VC:Continuous (V φ):=by
      have E:V φ=fun s=>deriv (fun x=>A x φ) s:=funext fun s=>S.curl s φ
      rw [E]
      exact S.angularRadialContinuous φ
    have FI:Integrable (F φ) μ:=(FC φ).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    have GD:∀ᵐs ∂μ,∀θ∈univ,HasDerivAt (fun x=>F x s) (V θ s) θ:=
      ae_of_all _ fun s θ _=>(S.radialAngular s θ).hasDerivAt
    have GB:∀ᵐs ∂μ,∀θ∈univ,‖V θ s‖≤m:=ae_of_all _ fun s θ _=>M s θ
    have BI:Integrable (fun _:ℝ=>m) μ:=by
      unfold μ
      exact integrable_const _
    obtain ⟨_,L⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ:=μ) (F:=F) (F':=V) (bound:=fun _=>m) (univ_mem (f:=𝓝 φ))
      (Eventually.of_forall fun θ=>(FC θ).aestronglyMeasurable) FI VC.aestronglyMeasurable GB BI GD
    have E:(fun θ=>∫s,F θ s ∂μ)=compactCompatibleSlopeGraph a R t:=by
      funext θ
      unfold compactCompatibleSlopeGraph μ F
      rw [intervalIntegral.integral_of_le T0]
    rw [E] at L
    apply L.congr_deriv
    have Z:(∫s,V φ s ∂μ)=∫s in a..t,deriv (fun x=>A x φ) s:=by
      unfold μ V
      rw [intervalIntegral.integral_of_le T0]
      apply integral_congr_ae
      exact ae_of_all _ fun s=>S.curl s φ
    rw [Z]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _=>(S.angularRadial s φ).hasDerivAt)
      ((S.angularRadialContinuous φ).intervalIntegrable _ _)]
    rw [S.angularSupport a (fun K=>lt_irrefl a K.1) φ,sub_zero]

theorem compact_compatible_graph_jets {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A):
    InteriorGraphJets (compactCompatibleSlopeGraph a R) := by
  constructor
  · intro t T φ
    exact (compact_compatible_graph_radial_derivative S t φ).differentiableAt
  · intro t T φ
    exact (compact_compatible_graph_angular_derivative S t φ).differentiableAt
  · intro t T φ
    apply (S.radialRadial t φ).congr_of_eventuallyEq
    exact Eventually.of_forall fun s=>(compact_compatible_graph_radial_derivative S s φ).deriv
  · intro t T φ
    apply (S.angularRadial t φ).congr_of_eventuallyEq
    exact Eventually.of_forall fun s=>(compact_compatible_graph_angular_derivative S s φ).deriv
  · intro t T φ
    apply (S.radialAngular t φ).congr_of_eventuallyEq
    exact Eventually.of_forall fun θ=>(compact_compatible_graph_radial_derivative S t θ).deriv
  · intro t T φ
    apply (S.angularAngular t φ).congr_of_eventuallyEq
    exact Eventually.of_forall fun θ=>(compact_compatible_graph_angular_derivative S t θ).deriv

theorem compact_compatible_graph_periodic {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A):CirclePeriodicGraph (compactCompatibleSlopeGraph a R) := by
  intro t φ
  unfold compactCompatibleSlopeGraph
  apply intervalIntegral.integral_congr
  intro x X
  exact S.radialPeriodic x φ

#print axioms compact_compatible_graph_angular_derivative
#print axioms compact_compatible_graph_jets
end AdS4CFT3.DiskQES.Angular
