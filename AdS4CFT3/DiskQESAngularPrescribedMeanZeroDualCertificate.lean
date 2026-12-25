import AdS4CFT3.DiskQESAngularPrescribedMeanZeroCurrentData

/-!
# Actual dual certificate for arbitrary continuous compact periodic mean-zero state sources
For the given source F with |F|≤M on the physical disk
and zero angular mean, the true angular primitive
comparison has weighted saturation
t²|j|² ≤ (4/27)(2π|ε|M)².
The measured divergence divided by ε is exactly the
independent given F. Thus below this explicit bound
it gives a full affine dual certificate and, under
strict inequality, a uniform genuine comparison gap.
No unknown nonlinear graph or harmonic truncation
is substituted for the given state.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_prescribed_mean_zero_source_memLp {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {a b : ℝ} (S : ∀x:ℝ×ℝ,x.1∉Icc a b→F x=0):
    MemLp F 2 diskMeasure:=actual_compact_chart_continuous_support_memLp C S

def prescribedMeanZeroPhysicalStateForce {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {a b : ℝ} (S : ∀x:ℝ×ℝ,x.1∉Icc a b→F x=0):DiskGradientL2:=
  (actual_prescribed_mean_zero_source_memLp C S).toLp F

theorem actual_prescribed_mean_zero_current_force {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0) {a₀ b₀ a b : ℝ}
    (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→F x=0) {eps : ℝ} (E : eps≠0):
    actualCompactCurrentStateForce (actual_prescribed_mean_zero_compact_current_data C P Z A L B R O S eps) eps=
      prescribedMeanZeroPhysicalStateForce C S := by
  have D:compatibleNonradialFluxSource eps compactDipoleDualRadialCurrent (prescribedMeanZeroAngularCurrent F eps)=F:=by
    funext x
    unfold compatibleNonradialFluxSource
    rw [compact_dipole_dual_radial_div,actual_prescribed_angular_primitive_divergence C eps,zero_add]
    field_simp [E]
  unfold actualCompactCurrentStateForce prescribedMeanZeroPhysicalStateForce
  apply MemLp.toLp_congr
  rw [D]

theorem actual_prescribed_mean_zero_dual_comparison_gap {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0) {a₀ b₀ a b : ℝ}
    (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→F x=0) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M) (eps : ℝ):
    let j:=compactPhysicalDualCurrent (actual_prescribed_mean_zero_compact_current_data C P Z A L B R O S eps)
    ∀ᵐx ∂diskMeasure,1-(4/27)*(2*π*|eps| * M)^2≤actualWeakDualGap j x := by
  dsimp only
  let j:=compactPhysicalDualCurrent (actual_prescribed_mean_zero_compact_current_data C P Z A L B R O S eps)
  obtain ⟨Q,T⟩:=actual_compact_physical_dual_current_reps (actual_prescribed_mean_zero_compact_current_data C P Z A L B R O S eps)
  filter_upwards [Q,T,ae_actual_depth,ae_actual_angular_chart] with x Q0 T0 X Y
  change 1-(4/27)*(2*π*|eps| * M)^2≤1-x.1^2*((j 0 x)^2+(j 1 x)^2)
  rw [Q0,T0,div_pow,div_pow,sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le),
    sq_sqrt (show 0≤angularWeight x.1 from (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le)]
  have D:(prescribedMeanZeroAngularCurrent F eps x.1 x.2)^2≤(2*π*|eps| * M)^2:=by
    have V:=actual_prescribed_angular_primitive_bound C M0 (U x.1 (Ioo_subset_Icc_self X))
      (Ioc_subset_Icc_self Y) eps
    have V0:=pow_le_pow_left₀ (abs_nonneg _) V 2
    rwa [sq_abs] at V0
  obtain ⟨N,H⟩:=actual_angular_dual_weight_sharp_bound X
  have E:x.1^2*((compactDipoleDualRadialCurrent x.1 x.2)^2/radialWeight x.1+
      (prescribedMeanZeroAngularCurrent F eps x.1 x.2)^2/angularWeight x.1)=
      x.1^4*ang x.1*(prescribedMeanZeroAngularCurrent F eps x.1 x.2)^2:=by
    unfold compactDipoleDualRadialCurrent angularWeight
    simp only [zero_pow (by norm_num : (2:ℕ)≠0),zero_div,zero_add,div_div_eq_mul_div,div_one]
    ring
  rw [E]
  apply sub_le_sub_left
  exact (mul_le_mul_of_nonneg_left D N).trans (mul_le_mul_of_nonneg_right H (sq_nonneg _))

theorem actual_prescribed_mean_zero_strict_dual_certificate {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0) {a₀ b₀ a b : ℝ}
    (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→F x=0) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h) {eps : ℝ} (E : 0<eps)
    (T : (4/27)*(2*π*|eps| * M)^2<1):
    let F0:=prescribedMeanZeroPhysicalStateForce C S
    let j:=compactPhysicalDualCurrent (actual_prescribed_mean_zero_compact_current_data C P Z A L B R O S eps)
    PhysicalAffineQESDualCertificate H Q F0 eps j ∧
      ∀ᵐx ∂diskMeasure,1-(4/27)*(2*π*|eps| * M)^2≤actualWeakDualGap j x := by
  dsimp only
  let D:=actual_prescribed_mean_zero_compact_current_data C P Z A L B R O S eps
  let j:=compactPhysicalDualCurrent D
  have G:=actual_prescribed_mean_zero_dual_comparison_gap C P Z A L B R O S M0 U eps
  have J:PhysicalDualCurrentAdmissible j:=by
    filter_upwards [G] with x X
    unfold actualWeakDualGap at X
    linarith only [X,T]
  refine ⟨⟨J,?_⟩,G⟩
  intro v
  rw [←actual_prescribed_mean_zero_current_force C P Z A L B R O S E.ne']
  exact actual_compact_dual_current_full_balance H Q D E v

#print axioms actual_prescribed_mean_zero_strict_dual_certificate
end AdS4CFT3.DiskQES.Angular
