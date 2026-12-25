import AdS4CFT3.DiskQESAngularSmoothScaledStatePointwiseBound
import AdS4CFT3.DiskQESAngularSmoothCompactCurrentL2

/-!
# Actual compact smooth linear current and Gram fields
For a smooth compact physical chart profile the true
weighted linear radial/angular momenta and Gram excess
are C¹ on the actual interior. Extending them by zero
off the physical chart is again C¹ because the supplied
surface vanishes in endpoint collars. This produces
jointly continuous compact physical representatives for
the true linear Jacobi divergence and Gram-derivative
work, which are required for quantitative actual L²
source comparison rather than purely pointwise Taylor
coefficients.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def compactPhysicalInteriorExtension (f : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  if x.1∈Ioo (0:ℝ) 1 then f x else 0

theorem compact_physical_interior_extension_support {f : ℝ×ℝ→ℝ} {a b : ℝ}
    (K : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→x.1∉Icc a b→f x=0) {x : ℝ×ℝ} (X : x.1∉Icc a b):
    compactPhysicalInteriorExtension f x=0 := by
  unfold compactPhysicalInteriorExtension
  by_cases T:x.1∈Ioo (0:ℝ) 1
  · rw [if_pos T,K x T X]
  · rw [if_neg T]

theorem compact_physical_interior_extension_contDiff {f : ℝ×ℝ→ℝ} {a b : ℝ}
    (A : 0<a) (B : b<1) (C : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 1 f x)
    (K : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→x.1∉Icc a b→f x=0):
    ContDiff ℝ 1 (compactPhysicalInteriorExtension f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases T:x.1∈Ioo (0:ℝ) 1
  · apply (C x T).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds T] with y Y
    change y.1∈Ioo (0:ℝ) 1 at Y
    unfold compactPhysicalInteriorExtension
    rw [if_pos Y]
  · have U:x.1∉Icc a b:=fun Y=>T ⟨A.trans_le Y.1,Y.2.trans_lt B⟩
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_fst).mem_nhds U] with y Y
    exact compact_physical_interior_extension_support K Y

def smoothCompactLinearRadialField (ψ : ℝ×ℝ→ℝ):ℝ×ℝ→ℝ:=
  compactPhysicalInteriorExtension (fun x=>radialWeight x.1*compactChartPartialR ψ x)

def smoothCompactLinearAngularField (ψ : ℝ×ℝ→ℝ):ℝ×ℝ→ℝ:=
  compactPhysicalInteriorExtension (fun x=>angularWeight x.1*compactChartPartialA ψ x)

def smoothCompactGramField (ψ : ℝ×ℝ→ℝ):ℝ×ℝ→ℝ:=
  compactPhysicalInteriorExtension (fun x=>K x.1 (compactChartPartialR ψ x) (compactChartPartialA ψ x))

theorem smooth_compact_linear_fields_contDiff {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A0 : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ContDiff ℝ 1 (smoothCompactLinearRadialField ψ) ∧
      ContDiff ℝ 1 (smoothCompactLinearAngularField ψ) ∧
      ContDiff ℝ 1 (smoothCompactGramField ψ) := by
  obtain ⟨R,A⟩:=smooth_compact_chart_partials_contDiff C
  have RP:∀x:ℝ×ℝ,x.1∉Icc a b→compactChartPartialR ψ x=0:=by
    intro x X
    rw [←compact_chart_radial_eq C x.1 x.2]
    exact (compact_chart_derivatives_outside S X).1
  have AP:∀x:ℝ×ℝ,x.1∉Icc a b→compactChartPartialA ψ x=0:=by
    intro x X
    rw [←compact_chart_angular_eq C x.1 x.2]
    exact (compact_chart_derivatives_outside S X).2
  have P:∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 1 (fun y=>radialWeight y.1) x:=by
    intro x X
    unfold radialWeight ang
    fun_prop (disch:=exact pow_ne_zero _ X.1.ne')
  have W:∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 1 (fun y=>angularWeight y.1) x:=by
    intro x X
    unfold angularWeight ang
    fun_prop (disch:=exact (mul_pos (sq_pos_of_pos X.1) (ang_pos X)).ne')
  refine ⟨?_,?_,?_⟩
  · exact compact_physical_interior_extension_contDiff A0 B (fun x X=>(P x X).mul R.contDiffAt)
      (fun x X T=>by rw [RP x T,mul_zero])
  · exact compact_physical_interior_extension_contDiff A0 B (fun x X=>(W x X).mul A.contDiffAt)
      (fun x X T=>by rw [AP x T,mul_zero])
  · apply compact_physical_interior_extension_contDiff A0 B
    · intro x X
      unfold K
      have L:ContDiffAt ℝ 1 (fun y:ℝ×ℝ=>ang y.1) x:=by unfold ang;fun_prop
      exact (L.mul (R.contDiffAt.pow 2)).add ((A.contDiffAt.pow 2).div L (ang_pos X).ne')
    · intro x X T
      unfold K
      rw [RP x T,AP x T]
      ring

theorem smooth_compact_linear_fields_support {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {x : ℝ×ℝ} (X : x.1∉Icc a b):
    smoothCompactLinearRadialField ψ x=0 ∧ smoothCompactLinearAngularField ψ x=0 ∧ smoothCompactGramField ψ x=0 := by
  obtain ⟨R,A⟩:=compact_chart_derivatives_outside S (φ:=x.2) X
  rw [compact_chart_radial_eq C] at R
  rw [compact_chart_angular_eq C] at A
  change compactChartPartialR ψ x=0 at R
  change compactChartPartialA ψ x=0 at A
  refine ⟨?_,?_,?_⟩
  · exact compact_physical_interior_extension_support
      (f:=fun y=>radialWeight y.1*compactChartPartialR ψ y) (a:=a) (b:=b)
      (fun y _ Y=>by rw [←compact_chart_radial_eq C,(compact_chart_derivatives_outside S Y).1,mul_zero]) X
  · exact compact_physical_interior_extension_support
      (f:=fun y=>angularWeight y.1*compactChartPartialA ψ y) (a:=a) (b:=b)
      (fun y _ Y=>by rw [←compact_chart_angular_eq C,(compact_chart_derivatives_outside S Y).2,mul_zero]) X
  · exact compact_physical_interior_extension_support
      (f:=fun y=>K y.1 (compactChartPartialR ψ y) (compactChartPartialA ψ y)) (a:=a) (b:=b)
      (fun y _ Y=>by rw [←compact_chart_radial_eq C,←compact_chart_angular_eq C,
        (compact_chart_derivatives_outside S Y).1,(compact_chart_derivatives_outside S Y).2];unfold K;ring) X

#print axioms smooth_compact_linear_fields_contDiff
#print axioms smooth_compact_linear_fields_support
end AdS4CFT3.DiskQES.Angular
