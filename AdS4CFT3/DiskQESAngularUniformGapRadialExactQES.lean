import AdS4CFT3.DiskQESAngularUniformGapRadialGraph
import AdS4CFT3.DiskQESAngularAffineQESDualReconstructionCriterion

/-!
# Genuine attained affine radial QES under the actual uniform tail gap

The reconstructed exact finite graph normalizes to
the true prescribed current balanced against *all*
periodic physical tests. Hence a full physical weak
QES exists at the specified source amplitude, even
when ε‖F‖₂ does not satisfy the earlier norm-small
sufficient condition. Its uniqueness, true entropy
minimum and exact dual attained value follow from
the actual Fenchel equality and nonlinear residual.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem general_radial_graph_normalizes {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ : ℝ} (E : 0≤eps) (D : 0<δ)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)):
    exactWeakAreaForceVector (diskEnergyVector (general_radial_uniform_gap_graph_physical S E D G))=
      generalRadialNaturalCurrent S eps := by
  let H:=general_radial_uniform_gap_graph_physical S E D G
  let h:=radialAffinePhysicalGraph eps F
  let u:=diskEnergyVector H
  obtain ⟨R,A⟩:=actual_weak_area_force_vector_representatives u
  obtain ⟨J,K⟩:=general_radial_natural_current_representatives S eps
  have Q:((u 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR h:=(physical_weighted_R_memLp H).coeFn_toLp
  have T:((u 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA h:=(physical_weighted_A_memLp H).coeFn_toLp
  ext i
  fin_cases i
  · 
    filter_upwards [R,J,Q,T,ae_actual_depth] with x U V RR AA X
    change ((exactWeakAreaForceVector u) 0) x=(generalRadialNaturalCurrent S eps) 0 x
    rw [U,V,RR,AA]
    unfold physicalWeightedR physicalWeightedA measuredGraphR measuredGraphA
    rw [general_radial_graph_derivative S E D X G,radial_affine_graph_angular,mul_zero,
      zero_pow (by norm_num : (2:ℕ)≠0),add_zero,mul_pow,
      sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le)]
    let p:=radialWeight x.1
    let r:=radialAffineChartSlope eps F x.1
    let j:=radialAffineStateCurrent eps F x.1
    have P:0<p:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
    have B:exactRadialAreaCurrent x.1 r=j:=by
      unfold r j
      rw [radial_affine_chart_slope_interior X]
      exact exact_radial_current_inverse X (D.trans_le (G x.1 X))
    unfold exactRadialAreaCurrent at B
    change sqrt p*r/sqrt (1+x.1^2*(p*r^2))=j/sqrt p
    have Z:0<sqrt (1+x.1^2*p*r^2):=sqrt_pos.mpr (by positivity)
    rw [show sqrt (1+x.1^2*(p*r^2))=sqrt (1+x.1^2*p*r^2) by congr 1;ring,←B]
    change sqrt p*r/sqrt (1+x.1^2*p*r^2)=(p*r/sqrt (1+x.1^2*p*r^2))/sqrt p
    field_simp [(sqrt_pos.mpr P).ne',Z.ne']
    rw [sq_sqrt P.le]
    ring
  · 
    filter_upwards [A,K,T] with x U V AA
    change ((exactWeakAreaForceVector u) 1) x=(generalRadialNaturalCurrent S eps) 1 x
    rw [U,V,AA]
    unfold physicalWeightedA measuredGraphA
    rw [radial_affine_graph_angular,mul_zero,zero_div]

def generalRadialExactQES {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps δ : ℝ} (E : 0≤eps) (D : 0<δ)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)):
    periodicPhysicalClosure H P:=
  ⟨diskEnergyVector (general_radial_uniform_gap_graph_physical S E D G),
    periodic_gradient_mem H P (general_radial_uniform_gap_graph_physical S E D G) (radial_affine_graph_periodic eps F)⟩

theorem actual_general_radial_uniform_gap_exact_qes {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps δ : ℝ} (E : 0<eps) (D : 0<δ)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)):
    exactPeriodicQESResidual H P (generalRadialExactQES H P S E.le D G) (generalRadialDiskForce S) eps=0 :=
  actual_physical_dual_normalized_gradient_residual H P _ E _ _
    (general_radial_current_certificate H P S eps fun x X=>D.le.trans (G x X))
    (general_radial_graph_normalizes S E.le D G)

theorem actual_general_radial_uniform_gap_qes_exists_unique {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps δ : ℝ} (E : 0<eps) (D : 0<δ)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)):
    ∃!u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (generalRadialDiskForce S) eps=0 := by
  let u:=generalRadialExactQES H P S E.le D G
  have U:=actual_general_radial_uniform_gap_exact_qes H P S E D G
  refine ⟨u,U,?_⟩
  intro v V
  exact exact_monotone_state_qes_unique H P (fun _=>generalRadialDiskForce S)
    (by intro x y;simp) E v u V U

theorem actual_general_radial_uniform_gap_dual_optimal {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps δ : ℝ} (E : 0<eps) (D : 0<δ)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)):
    ∀k,PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps k→
      actualWeakAreaDualCost (generalRadialNaturalCurrent S eps)≤actualWeakAreaDualCost k := by
  let u:=generalRadialExactQES H P S E.le D G
  have U:=actual_general_radial_uniform_gap_exact_qes H P S E D G
  have M:∀k,PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps k→
    actualWeakAreaDualCost (exactWeakAreaForceVector u.1)≤actualWeakAreaDualCost k:=
    (actual_exact_affine_qes_dual_attainment H P _ E u U).2.2
  change ∀k,PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps k→actualWeakAreaDualCost
    (exactWeakAreaForceVector (diskEnergyVector (general_radial_uniform_gap_graph_physical S E.le D G)))≤actualWeakAreaDualCost k at M
  rwa [general_radial_graph_normalizes S E.le D G] at M

#print axioms actual_general_radial_uniform_gap_qes_exists_unique
#print axioms actual_general_radial_uniform_gap_dual_optimal
end AdS4CFT3.DiskQES.Angular
