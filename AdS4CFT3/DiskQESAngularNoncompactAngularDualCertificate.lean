import AdS4CFT3.DiskQESAngularNoncompactAngularCurrentGreen

/-!
# Actual full-space dual certificate of noncompact radial mean-zero state sources
The genuine angular primitive current has true full
disk Green work for every physical periodic trial.
Its actual weighted L² pairing and measured state
height pairing match that Green equation exactly.
Density and continuous physical height reconstruction
extend balance to every complete periodic weak gradient,
without requiring a radial support cutoff or making
any hidden classical regularity claim at the endpoints.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_noncompact_angular_current_test_pair {F : ℝ×ℝ→ℝ} (C : Continuous F)
    (eps : ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    inner ℝ (actualMeanZeroNoncompactAngularDualCurrent C eps) (diskEnergyVector G)=
      ∫x,prescribedMeanZeroAngularCurrent F eps x.1 x.2*measuredGraphA g x ∂diskMeasure := by
  rw [actual_weak_energy_pair_integral]
  apply integral_congr_ae
  have R:=actual_mean_zero_noncompact_current_radial_zero C eps
  have A:=actual_mean_zero_noncompact_current_angular_representative C eps
  have T:((diskEnergyVector G) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA g:=(physical_weighted_A_memLp G).coeFn_toLp
  filter_upwards [R,A,T,ae_actual_depth] with x X Y V U
  rw [X,Y,V,zero_mul,zero_add]
  unfold physicalWeightedA
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos U.1) (ang_pos U))
  field_simp [(sqrt_pos.mpr W).ne']

theorem actual_noncompact_angular_source_test_pair {F : ℝ×ℝ→ℝ} (C : Continuous F)
    (eps : ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    eps*inner ℝ (actualPrescribedContinuousStateForce C) (diskPhysicalHeightL2 G)=
      ∫x,eps*F x*measuredGraphHeight g x ∂diskMeasure := by
  unfold actualPrescribedContinuousStateForce diskPhysicalHeightL2
  rw [actual_L2_inner_real,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by ring

theorem actual_noncompact_angular_current_complete_balance {F : ℝ×ℝ→ℝ} (C : Continuous F)
    (P : CirclePeriodicGraph (compactChartGraph F)) (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0)
    (eps : ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h)
    (v : periodicPhysicalClosure H Q):
    inner ℝ (actualMeanZeroNoncompactAngularDualCurrent C eps) v.1+
      eps*inner ℝ (actualPrescribedContinuousStateForce C) (periodicHeightOperator H Q v)=0 := by
  obtain ⟨g,L⟩:=periodic_closure_actual_approximants H Q v.2
  let w:=fun n:ℕ=>(⟨diskEnergyVector (g n).2.1,periodic_gradient_mem H Q (g n).2.1 (g n).2.2⟩:periodicPhysicalClosure H Q)
  have V:Tendsto w atTop (𝓝 v):=tendsto_subtype_rng.mpr L
  have N:Tendsto (fun n=>periodicHeightOperator H Q (w n)) atTop (𝓝 (periodicHeightOperator H Q v)):=
    (periodicHeightOperator H Q).continuous.continuousAt.tendsto.comp V
  have T:=((tendsto_const_nhds (x:=actualMeanZeroNoncompactAngularDualCurrent C eps)).inner (𝕜:=ℝ) L).add
    (((tendsto_const_nhds (x:=actualPrescribedContinuousStateForce C)).inner (𝕜:=ℝ) N).const_mul eps)
  have Z0:Tendsto (fun n=>inner ℝ (actualMeanZeroNoncompactAngularDualCurrent C eps) (diskEnergyVector (g n).2.1)+
      eps*inner ℝ (actualPrescribedContinuousStateForce C) (periodicHeightOperator H Q (w n))) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro n
    rw [actual_noncompact_angular_current_test_pair C eps (g n).2.1,
      show periodicHeightOperator H Q (w n)=diskPhysicalHeightL2 (g n).2.1 from
        periodic_height_operator_actual H Q (g n).2.1 (g n).2.2,
      actual_noncompact_angular_source_test_pair C eps (g n).2.1]
    linarith only [actual_noncompact_angular_primitive_full_green C P Z eps (g n).2.1 (g n).2.2]
  exact tendsto_nhds_unique T Z0

theorem actual_noncompact_mean_zero_strict_dual_certificate {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h) (eps : ℝ)
    (T : (4/27)*(2*π*|eps| * M)^2<1):
    let j:=actualMeanZeroNoncompactAngularDualCurrent C eps
    PhysicalAffineQESDualCertificate H Q (actualPrescribedContinuousStateForce C) eps j ∧
      ∀ᵐx ∂diskMeasure,1-(4/27)*(2*π*|eps| * M)^2≤actualWeakDualGap j x := by
  dsimp only
  have G:=actual_mean_zero_noncompact_current_saturation C M0 U eps
  refine ⟨⟨?_,actual_noncompact_angular_current_complete_balance C P Z eps H Q⟩,?_⟩
  · filter_upwards [G] with x X
    exact X.trans T.le
  · filter_upwards [G] with x X
    exact sub_le_sub_left X 1

#print axioms actual_noncompact_mean_zero_strict_dual_certificate
end AdS4CFT3.DiskQES.Angular
