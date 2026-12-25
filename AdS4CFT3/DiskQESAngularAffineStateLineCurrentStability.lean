import AdS4CFT3.DiskQESAngularAffineStateLineDualLipschitz

/-!
# Hölder stability of the actually optimal physical measured currents along a state segment
The exact optimal dual midpoint cost gap controls the
true Hilbert norm difference between two independent
state optima. The dual value Lipschitz bound therefore
gives ‖j_s−j_t‖²≤8C|s−t| on the central state segment.
The original unregularized generalized-entropy
infimum is Lipschitz with 2C/ε. This supplies
nonperturbative state dependence of actual physical
dual solutions and full variational entropy values,
without assuming differentiability or attainment of
the original primal QES.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_affine_state_line_optimal_current_holder {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps : ℝ)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G (-1)) eps j)
    (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k)
    {s t : ℝ} (S : s∈Icc (-(1/2):ℝ) (1/2)) (T : t∈Icc (-(1/2):ℝ) (1/2))
    {u v : DiskEnergyHilbert} (U : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G s) eps u)
    (V : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G t) eps v)
    (M : ∀w,PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G s) eps w→actualWeakAreaDualCost u≤actualWeakAreaDualCost w)
    (N : ∀w,PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G t) eps w→actualWeakAreaDualCost v≤actualWeakAreaDualCost w):
    ‖u-v‖^2≤8*max (actualWeakAreaDualCost j) (actualWeakAreaDualCost k)*|s-t| := by
  let f:=physicalAffineStateLineDualValue H P F G eps
  let C:=max (actualWeakAreaDualCost j) (actualWeakAreaDualCost k)
  let m:=(s+t)/2
  have M0:m∈Icc (-(1/2):ℝ) (1/2):=⟨by unfold m;linarith only [S.1,T.1],by unfold m;linarith only [S.2,T.2]⟩
  have A:=actual_affine_optimal_dual_midpoint_state_gap H P eps U V M N
  have E:(1/2:ℝ) • (physicalAffineStateLine F G s+physicalAffineStateLine F G t)=physicalAffineStateLine F G m:=by
    unfold physicalAffineStateLine m
    module
  rw [E] at A
  change f m+‖u-v‖^2/8≤(f s+f t)/2 at A
  have B:=actual_affine_state_line_dual_value_lipschitz H P F G eps J K S M0
  have D:=actual_affine_state_line_dual_value_lipschitz H P F G eps J K T M0
  have B0:|s-m|=|s-t|/2:=by
    rw [show s-m=(s-t)/2 by unfold m;ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have D0:|t-m|=|s-t|/2:=by
    rw [show t-m=(t-s)/2 by unfold m;ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm t s]
  rw [B0] at B
  rw [D0] at D
  have B1:f s-f m≤2*C*(|s-t|/2):=(le_abs_self _).trans B
  have D1:f t-f m≤2*C*(|s-t|/2):=(le_abs_self _).trans D
  nlinarith only [A,B1,D1]

theorem actual_affine_state_line_entropy_infimum_eq_dual_value {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G (-1)) eps j)
    (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k)
    {s : ℝ} (S : s∈Icc (-1:ℝ) 1):
    sInf (range (fun u:periodicPhysicalClosure H P=>
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (physicalAffineStateLine F G s)) u eps))=
      -physicalAffineStateLineDualValue H P F G eps s/eps := by
  obtain ⟨u,⟨U,M⟩,_⟩:=actual_physical_affine_dual_minimum_exists_unique H P (physicalAffineStateLine F G s) eps
    (actual_affine_state_line_feasible H P F G eps J K S)
  unfold physicalAffineStateLineDualValue
  rw [actual_affine_optimal_dual_value_eq_cost H P (physicalAffineStateLine F G s) eps u U M]
  exact actual_affine_physical_generalized_entropy_infimum_eq_dual H P _ E u U M

theorem actual_affine_state_line_entropy_infimum_lipschitz {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G (-1)) eps j)
    (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k)
    {s t : ℝ} (S : s∈Icc (-(1/2):ℝ) (1/2)) (T : t∈Icc (-(1/2):ℝ) (1/2)):
    let f:=fun r=>sInf (range (fun u:periodicPhysicalClosure H P=>
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (physicalAffineStateLine F G r)) u eps))
    |f s-f t|≤(2*max (actualWeakAreaDualCost j) (actualWeakAreaDualCost k)/eps)*|s-t| := by
  dsimp only
  have S0:s∈Icc (-1:ℝ) 1:=⟨by linarith only [S.1],by linarith only [S.2]⟩
  have T0:t∈Icc (-1:ℝ) 1:=⟨by linarith only [T.1],by linarith only [T.2]⟩
  rw [actual_affine_state_line_entropy_infimum_eq_dual_value H P F G E J K S0,
    actual_affine_state_line_entropy_infimum_eq_dual_value H P F G E J K T0]
  let f:=physicalAffineStateLineDualValue H P F G eps
  change |-f s/eps-(-f t/eps)|≤_
  rw [show -f s/eps-(-f t/eps)=-(f s-f t)/eps by ring,abs_div,abs_neg,abs_of_pos E]
  exact (div_le_div_of_nonneg_right (actual_affine_state_line_dual_value_lipschitz H P F G eps J K S T) E.le).trans_eq (by ring)

#print axioms actual_affine_state_line_optimal_current_holder
#print axioms actual_affine_state_line_entropy_infimum_lipschitz
end AdS4CFT3.DiskQES.Angular
