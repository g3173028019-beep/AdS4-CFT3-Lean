import AdS4CFT3.DiskQESAngularPrescribedSourceRadialMeanModel

/-!
# General independent continuous compact-source dual certificate including a nonzero angular mean
Split an arbitrary supplied continuous periodic compact
radial state into its actual circular mean and zero-mean
remainder. The mean supplies a genuine radial exact
current and the remainder an actual angular primitive.
Their weighted components are orthogonal in the
literal radial/angular chart, hence their saturation
squares add, not merely a crude doubled-amplitude sum.
For explicit smallness
(εM)²+(4/27)(4π|ε|M)²<1
the combined measured current has a uniform positive
gap and exactly the desired full state divergence.
This retains arbitrary angular mixing and a nonzero
mean; it is not a manufactured nonlinear graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def generalPrescribedSourceSaturationBound (eps M : ℝ):ℝ:=
  (eps*M)^2+(4/27)*(4*π*|eps| * M)^2

theorem actual_general_prescribed_compact_source_strict_certificate {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    {a₀ b₀ a b : ℝ} (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→F x=0) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h) {eps : ℝ} (E : 0<eps)
    (T : generalPrescribedSourceSaturationBound eps M<1):
    ∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H Q (prescribedMeanZeroPhysicalStateForce C S) eps k ∧
      ∀ᵐx ∂diskMeasure,1-generalPrescribedSourceSaturationBound eps M≤actualWeakDualGap k x := by
  have T0:(eps*M)^2+(4/27)*(4*π*|eps| * M)^2<1:=T
  have C0:eps*M<1:=by
    apply (sq_lt_sq₀ (mul_nonneg E.le M0) zero_le_one).mp
    nlinarith only [T0,sq_nonneg (4*π*|eps| * M)]
  let D:=actual_prescribed_circular_mean_small_radial_model C (A.trans L) (R.trans B) M0 S U E.le C0
  let jr:=radialAffinePhysicalDualCurrent D
  let F0:=prescribedMeanZeroRemainder F
  have C1:Continuous F0:=actual_prescribed_mean_zero_remainder_continuous C
  have P1:CirclePeriodicGraph (compactChartGraph F0):=actual_prescribed_mean_zero_remainder_periodic P
  have Z1:∀t:ℝ,(∫η in (0:ℝ)..2*π,F0 (t,η))=0:=actual_prescribed_mean_zero_remainder_integral C
  have S1:∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→F0 x=0:=fun x X=>actual_prescribed_remainder_support S X
  have U1:∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F0 (t,φ)|≤2*M:=
    fun t X φ Y=>actual_prescribed_mean_zero_remainder_bound C M0 (U t X) Y
  have T1:(4/27)*(2*π*|eps| *(2*M))^2<1:=by
    rw [show 2*π*|eps| *(2*M)=4*π*|eps| * M by ring]
    nlinarith only [T0,sq_nonneg (eps*M)]
  let K:=actual_prescribed_mean_zero_compact_current_data C1 P1 Z1 A L B R O S1 eps
  let ja:=compactPhysicalDualCurrent K
  have JR:=actual_radial_affine_dual_certificate_any_reference H Q D E
  obtain ⟨JA,G⟩:=actual_prescribed_mean_zero_strict_dual_certificate C1 P1 Z1 A L B R O S1
    (mul_nonneg (by norm_num) M0) U1 H Q E T1
  have RG:=actual_radial_affine_dual_quantitative_saturation D
  obtain ⟨_,RA⟩:=actual_radial_affine_dual_current_representatives D
  obtain ⟨AR,_⟩:=actual_compact_physical_dual_current_reps K
  have AR0:((ja 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] fun _=>0:=AR.trans (ae_of_all _ fun x=>by
    unfold compactDipoleDualRadialCurrent
    simp)
  have D0:radialAffineSourceNorm (prescribedCircularMean F)≤M:=
    actual_prescribed_circular_mean_radial_norm_bound C (A.trans L) (R.trans B) M0 S U
  have D1:(eps*radialAffineSourceNorm (prescribedCircularMean F))^2≤(eps*M)^2:=
    pow_le_pow_left₀ (mul_nonneg E.le (radial_affine_source_norm_nonneg _)) (mul_le_mul_of_nonneg_left D0 E.le) 2
  have G0:∀ᵐx ∂diskMeasure,1-generalPrescribedSourceSaturationBound eps M≤actualWeakDualGap (jr+ja) x := by
    filter_upwards [G,RG,RA,AR0,Lp.coeFn_add (jr 0) (ja 0),Lp.coeFn_add (jr 1) (ja 1)] with x A0 B0 R0 A1 U0 U2
    change 1-(4/27)*(2*π*|eps| *(2*M))^2≤1-x.1^2*((ja 0 x)^2+(ja 1 x)^2) at A0
    change x.1^2*((jr 0 x)^2+(jr 1 x)^2)≤(eps*radialAffineSourceNorm (prescribedCircularMean F))^2 at B0
    change jr 1 x=0 at R0
    change ja 0 x=0 at A1
    unfold actualWeakDualGap generalPrescribedSourceSaturationBound
    change 1-((eps*M)^2+(4/27)*(4*π*|eps| * M)^2)≤1-x.1^2*(((jr 0+ja 0:DiskGradientL2) x)^2+
      ((jr 1+ja 1:DiskGradientL2) x)^2)
    rw [U0,U2,Pi.add_apply,Pi.add_apply,R0,A1,add_zero,zero_add]
    rw [R0,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at B0
    rw [A1,zero_pow (by norm_num : (2:ℕ)≠0),zero_add,show 2*π*|eps| *(2*M)=4*π*|eps| * M by ring] at A0
    linarith only [B0,D1,A0]
  have J0:PhysicalDualCurrentAdmissible (jr+ja):=by
    filter_upwards [G0] with x X
    unfold actualWeakDualGap at X
    linarith only [X,T]
  refine ⟨jr+ja,⟨J0,?_⟩,G0⟩
  intro v
  rw [inner_add_left,←actual_prescribed_original_force_decomposition C S D,inner_add_left]
  have A0:=JR.2 v
  have B0:=JA.2 v
  change inner ℝ jr v.1+eps*inner ℝ (radialAffineDiskForce D) (periodicHeightOperator H Q v)=0 at A0
  change inner ℝ ja v.1+eps*inner ℝ (prescribedMeanZeroPhysicalStateForce C1 S1) (periodicHeightOperator H Q v)=0 at B0
  linarith only [A0,B0]

#print axioms actual_general_prescribed_compact_source_strict_certificate
end AdS4CFT3.DiskQES.Angular
