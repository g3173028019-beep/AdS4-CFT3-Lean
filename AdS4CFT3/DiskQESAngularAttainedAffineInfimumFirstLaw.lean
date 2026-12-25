import AdS4CFT3.DiskQESAngularAttainedDualSegmentDerivative
import AdS4CFT3.DiskQESAngularAffineStateLineCurrentStability

/-!
# First law of the full physical affine entropy infimum at an attained base

An exact weak physical affine QES at F supplies a
normalized optimum j and an L² inverse u. Suppose
only that the independent nearby states F±G have
feasible measured dual currents, not that either has
an attained primal surface. Actual current blends
give nearby feasible comparisons and their true
one-sided dual derivatives are exactly the base
height work. Fenchel equality at F gives the matching
global lower supporting derivative to the optimal
dual value. Thus its two-sided derivative and the
physical primal entropy infimum derivative coincide
with the base QES first-order state work, with no
uniform slope or nearby original attainment premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_attained_affine_state_line_dual_right_derivative {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2)
    {eps : ℝ} (E : 0<eps) (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0)
    (k : DiskEnergyHilbert) (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k):
    Tendsto (fun s:ℝ=>(physicalAffineStateLineDualValue H P F G eps s-
      physicalAffineStateLineDualValue H P F G eps 0)/s) (𝓝[>] 0)
      (𝓝 (-eps*inner ℝ G (periodicHeightOperator H P u))) := by
  let j:=exactWeakAreaForceVector u.1
  let f:=physicalAffineStateLineDualValue H P F G eps
  let d:= -eps*inner ℝ G (periodicHeightOperator H P u)
  obtain ⟨J,V,M⟩:=actual_exact_affine_qes_dual_attainment H P F E u Q
  have Z:physicalAffineStateLine F G 0=F:=by unfold physicalAffineStateLine;simp
  have f0:f 0=actualWeakAreaDualCost j:=by
    unfold f physicalAffineStateLineDualValue
    rw [Z]
    exact actual_affine_optimal_dual_value_eq_cost H P F eps j J M
  have W:inner ℝ (k-j) u.1=d:=by
    have A:=J.2 u
    have B:=K.2 u
    unfold physicalAffineStateLine at B
    rw [one_smul,inner_add_left] at B
    rw [inner_sub_left]
    unfold d
    linarith only [A,B]
  have T:=actual_attained_dual_segment_right_derivative u.1 k K.1
  change Tendsto (fun s:ℝ=>(actualWeakAreaDualCost (physicalDualBlend j k s)-actualWeakAreaDualCost j)/s)
    (𝓝[>] 0) (𝓝 (inner ℝ (k-j) u.1)) at T
  rw [W,←f0] at T
  change Tendsto (fun s:ℝ=>(f s-f 0)/s) (𝓝[>] 0) (𝓝 d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s S
    have B:=actual_affine_dual_state_blend_certificate H P eps J K S.1.le S.2
    have L:(1-s) • F+s • physicalAffineStateLine F G 1=physicalAffineStateLine F G s:=by
      unfold physicalAffineStateLine;module
    rw [L] at B
    obtain ⟨v,⟨V0,M0⟩,_⟩:=actual_physical_affine_dual_minimum_exists_unique H P _ eps ⟨_,B⟩
    have C:f s=actualWeakAreaDualCost v:=actual_affine_optimal_dual_value_eq_cost H P _ eps v V0 M0
    have A:=actual_weak_area_fenchel_inequality v u.1 V0.1
    have A0:=actual_weak_area_fenchel_equality u.1
    have P0:=J.2 u
    have P1:=V0.2 u
    unfold physicalAffineStateLine at P1
    rw [inner_add_left,real_inner_smul_left] at P1
    apply (le_div_iff₀ S.1).mpr
    rw [C,f0]
    unfold d
    nlinarith only [A,A0,P0,P1]
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s S
    have B:=actual_affine_dual_state_blend_certificate H P eps J K S.1.le S.2
    have L:(1-s) • F+s • physicalAffineStateLine F G 1=physicalAffineStateLine F G s:=by
      unfold physicalAffineStateLine;module
    rw [L] at B
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (actual_affine_optimal_dual_value_le_feasible H P _ eps _ B) _) S.1.le

theorem actual_attained_affine_state_line_dual_derivative {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2)
    {eps : ℝ} (E : 0<eps) (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0)
    (j k : DiskEnergyHilbert)
    (J : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G (-1)) eps j)
    (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k):
    HasDerivAt (physicalAffineStateLineDualValue H P F G eps)
      (-eps*inner ℝ G (periodicHeightOperator H P u)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,←nhdsLT_sup_nhdsGT,tendsto_sup]
  simp only [zero_add,smul_eq_mul,←div_eq_inv_mul]
  refine ⟨?_,actual_attained_affine_state_line_dual_right_derivative H P F G E u Q k K⟩
  have A:physicalAffineStateLine F (-G) 1=physicalAffineStateLine F G (-1):=by
    unfold physicalAffineStateLine;module
  have J0:PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F (-G) 1) eps j:=by rwa [A]
  have D:=actual_attained_affine_state_line_dual_right_derivative H P F (-G) E u Q j J0
  have L: Tendsto (fun s:ℝ=>-s) (𝓝[<] 0) (𝓝[>] 0):=by
    simpa only [neg_zero] using (tendsto_neg_nhdsLT (a:=(0:ℝ)))
  have B:∀s:ℝ,physicalAffineStateLineDualValue H P F (-G) eps s=
      physicalAffineStateLineDualValue H P F G eps (-s):=by
    intro s
    unfold physicalAffineStateLineDualValue physicalAffineStateLine
    have Y:s • (-G)=(-s) • G:=by module
    rw [Y]
  have C:=(D.comp L).neg
  rw [inner_neg_left] at C
  have E0:-(-eps*(-inner ℝ G (periodicHeightOperator H P u)))=
      -eps*inner ℝ G (periodicHeightOperator H P u):=by ring
  rw [E0] at C
  apply C.congr
  intro s
  simp only [Function.comp_apply,B,neg_neg,neg_zero,div_neg,neg_neg]

theorem actual_attained_affine_entropy_infimum_first_law {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2)
    {eps : ℝ} (E : 0<eps) (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0)
    (j k : DiskEnergyHilbert)
    (J : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G (-1)) eps j)
    (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k):
    HasDerivAt (fun s:ℝ=>sInf (range (fun v:periodicPhysicalClosure H P=>
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (physicalAffineStateLine F G s)) v eps)))
      (inner ℝ G (periodicHeightOperator H P u)) 0 := by
  have A:=((actual_attained_affine_state_line_dual_derivative H P F G E u Q j k J K).neg).div_const eps
  have B:-(-eps*inner ℝ G (periodicHeightOperator H P u))/eps=inner ℝ G (periodicHeightOperator H P u):=by
    field_simp [E.ne']
  rw [B] at A
  apply A.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with s S
  exact (actual_affine_state_line_entropy_infimum_eq_dual_value H P F G E J K (show s∈Icc (-1:ℝ) 1 from ⟨S.1.le,S.2.le⟩))

#print axioms actual_attained_affine_entropy_infimum_first_law
end AdS4CFT3.DiskQES.Angular
