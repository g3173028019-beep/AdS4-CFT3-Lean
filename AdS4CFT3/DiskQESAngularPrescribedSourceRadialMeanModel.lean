import AdS4CFT3.DiskQESAngularRadialDualCurrentCertificate
import AdS4CFT3.DiskQESAngularRadialFeedbackSourceNorm

/-!
# Actual L² radial model for the circular mean of a prescribed compact source
The circular mean of a continuous compact-interior
physical source inherits radial support and a genuine
uniform |mean|≤M bound globally (zero outside the
physical strip), hence actual measured radial L²
norm ≤M. The already constructed exact small radial
state current is available under εM<1. This gives
the actual zero angular-mode contribution to a general
independently specified nonuniform affine state.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_prescribed_circular_mean_global_bound {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {a b M : ℝ} (A : 0<a) (B : b<1) (M0 : 0≤M)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→F x=0)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M):
    ∀t:ℝ,‖prescribedCircularMean F t‖≤M := by
  intro t
  by_cases T:t∈Icc (0:ℝ) 1
  · rw [Real.norm_eq_abs]
    exact actual_prescribed_circular_mean_bound C M0 (U t T)
  · have V:t∉Icc a b:=fun X=>T ⟨A.le.trans X.1,X.2.trans B.le⟩
    rw [actual_prescribed_circular_mean_support S V,norm_zero]
    exact M0

theorem actual_prescribed_circular_mean_radial_norm_bound {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {a b M : ℝ} (A : 0<a) (B : b<1) (M0 : 0≤M)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→F x=0)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M):
    radialAffineSourceNorm (prescribedCircularMean F)≤M :=
  actual_bounded_radial_source_L2 M0 (actual_prescribed_circular_mean_continuous C).measurable
    (actual_prescribed_circular_mean_global_bound C A B M0 S U)

theorem actual_prescribed_circular_mean_small_radial_model {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {a b M : ℝ} (A : 0<a) (B : b<1) (M0 : 0≤M)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→F x=0)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M) {eps : ℝ} (E : 0≤eps)
    (T : eps*M<1):SmallRadialAffineState eps (prescribedCircularMean F) := by
  have V:=actual_prescribed_circular_mean_continuous C
  exact ⟨actual_bounded_radial_source_memLp V.measurable (actual_prescribed_circular_mean_global_bound C A B M0 S U),
    V.measurable,fun t _=>V.continuousAt,E,
    (mul_le_mul_of_nonneg_left (actual_prescribed_circular_mean_radial_norm_bound C A B M0 S U) E).trans_lt T⟩

theorem actual_prescribed_original_force_decomposition {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {a b eps : ℝ} (S : ∀x:ℝ×ℝ,x.1∉Icc a b→F x=0)
    (R : SmallRadialAffineState eps (prescribedCircularMean F)):
    radialAffineDiskForce R+
      prescribedMeanZeroPhysicalStateForce (actual_prescribed_mean_zero_remainder_continuous C) (fun x X=>actual_prescribed_remainder_support S (x:=x) X)=
      prescribedMeanZeroPhysicalStateForce C S := by
  let z:=radialAffineDiskForce R
  let w:=prescribedMeanZeroPhysicalStateForce (actual_prescribed_mean_zero_remainder_continuous C) (fun x X=>actual_prescribed_remainder_support S (x:=x) X)
  let u:=prescribedMeanZeroPhysicalStateForce C S
  have A:(z:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>prescribedCircularMean F x.1):=
    (radial_affine_disk_source_memLp R).coeFn_toLp
  have B:(w:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] prescribedMeanZeroRemainder F:=
    (actual_prescribed_mean_zero_source_memLp (actual_prescribed_mean_zero_remainder_continuous C)
      (fun x X=>actual_prescribed_remainder_support S (x:=x) X)).coeFn_toLp
  have C0:(u:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] F:=(actual_prescribed_mean_zero_source_memLp C S).coeFn_toLp
  change z+w=u
  apply Lp.ext
  filter_upwards [A,B,C0,Lp.coeFn_add z w] with x U V W T
  rw [T,Pi.add_apply,U,V,W]
  unfold prescribedMeanZeroRemainder
  ring

#print axioms actual_prescribed_circular_mean_small_radial_model
#print axioms actual_prescribed_original_force_decomposition
end AdS4CFT3.DiskQES.Angular
