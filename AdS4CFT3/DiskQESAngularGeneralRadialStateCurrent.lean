import AdS4CFT3.DiskQESAngularRadialDualCurrentCertificate

/-!
# Genuine radial state current independent of the small-source certificate

An arbitrary supplied measured L² radial source, continuous
in the interior, has a natural tail current for every
physical amplitude ε≥0. The exact complete periodic
divergence balance follows by scaling a verified small
amplitude reference certificate. Its weighted radial
current is J/√p and angular component zero. No
saturation or existence assumption is made here:
admissibility is a distinct pointwise condition.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

structure PrescribedRadialAffineSource (F : ℝ→ℝ) : Prop where
  sourceL2 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))
  sourceMeasurable : Measurable F
  sourceContinuous : ∀t∈Ioo (0:ℝ) 1,ContinuousAt F t

def radialReferenceAmplitude (F : ℝ→ℝ):ℝ:=1/(1+radialAffineSourceNorm F)

theorem radial_reference_amplitude_pos (F : ℝ→ℝ):0<radialReferenceAmplitude F:=by
  unfold radialReferenceAmplitude
  exact div_pos zero_lt_one (by linarith only [radial_affine_source_norm_nonneg F])

theorem radial_reference_small_state {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F):
    SmallRadialAffineState (radialReferenceAmplitude F) F := by
  refine ⟨S.sourceL2,S.sourceMeasurable,S.sourceContinuous,(radial_reference_amplitude_pos F).le,?_⟩
  unfold radialReferenceAmplitude
  rw [div_mul_eq_mul_div,one_mul]
  exact (div_lt_iff₀ (by linarith only [radial_affine_source_norm_nonneg F])).mpr (by linarith)

def generalRadialDiskForce {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F):DiskGradientL2:=
  radialAffineDiskForce (radial_reference_small_state S)

def generalRadialNaturalCurrent {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ):DiskEnergyHilbert:=
  (eps/radialReferenceAmplitude F) • radialAffinePhysicalDualCurrent (radial_reference_small_state S)

theorem general_radial_current_scalar (F : ℝ→ℝ) (eps t : ℝ):
    (eps/radialReferenceAmplitude F)*radialAffineStateCurrent (radialReferenceAmplitude F) F t=
      radialAffineStateCurrent eps F t := by
  unfold radialAffineStateCurrent
  field_simp [(radial_reference_amplitude_pos F).ne']

theorem general_radial_natural_current_representatives {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ):
    ((generalRadialNaturalCurrent S eps) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      (fun x=>radialAffineStateCurrent eps F x.1/sqrt (radialWeight x.1)) ∧
    ((generalRadialNaturalCurrent S eps) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun _=>0) := by
  let r:=eps/radialReferenceAmplitude F
  let j:=radialAffinePhysicalDualCurrent (radial_reference_small_state S)
  obtain ⟨R,A⟩:=actual_radial_affine_dual_current_representatives (radial_reference_small_state S)
  constructor
  · filter_upwards [Lp.coeFn_smul r (j 0),R] with x U V
    change (r • j 0:DiskGradientL2) x=_
    rw [U,Pi.smul_apply,smul_eq_mul,V,←mul_div_assoc]
    exact congrArg (fun z:ℝ=>z/sqrt (radialWeight x.1)) (general_radial_current_scalar F eps x.1)
  · filter_upwards [Lp.coeFn_smul r (j 1),A] with x U V
    change (r • j 1:DiskGradientL2) x=0
    rw [U,Pi.smul_apply,smul_eq_mul,V,mul_zero]

theorem general_radial_current_actual_balance {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) (v : periodicPhysicalClosure H P):
    inner ℝ (generalRadialNaturalCurrent S eps) v.1+
      eps*inner ℝ (generalRadialDiskForce S) (periodicHeightOperator H P v)=0 := by
  let a:=radialReferenceAmplitude F
  have J:=actual_radial_affine_dual_certificate_any_reference H P (radial_reference_small_state S)
    (radial_reference_amplitude_pos F)
  have B:=J.2 v
  unfold generalRadialNaturalCurrent generalRadialDiskForce
  rw [real_inner_smul_left]
  have A:radialReferenceAmplitude F≠0:=(radial_reference_amplitude_pos F).ne'
  change _=0
  field_simp [A]
  linear_combination eps*B

theorem general_radial_natural_current_gap {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ):
    actualWeakDualGap (generalRadialNaturalCurrent S eps)=ᵐ[diskMeasure]
      (fun x=>exactRadialCurrentGap x.1 (radialAffineStateCurrent eps F x.1)) := by
  obtain ⟨R,A⟩:=general_radial_natural_current_representatives S eps
  filter_upwards [R,A,ae_actual_depth] with x U V X
  unfold actualWeakDualGap exactRadialCurrentGap
  rw [U,V,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,div_pow,
    sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le),mul_div_assoc]

theorem general_radial_current_certificate {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ)
    (G : ∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps
      (generalRadialNaturalCurrent S eps) := by
  refine ⟨?_,general_radial_current_actual_balance H P S eps⟩
  filter_upwards [general_radial_natural_current_gap S eps,ae_actual_depth] with x A X
  have B:=G x.1 X
  rw [←A] at B
  unfold actualWeakDualGap at B
  linarith only [B]

#print axioms general_radial_current_actual_balance
#print axioms general_radial_current_certificate
end AdS4CFT3.DiskQES.Angular
