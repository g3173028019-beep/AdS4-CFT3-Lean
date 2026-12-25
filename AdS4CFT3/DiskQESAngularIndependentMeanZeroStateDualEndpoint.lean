import AdS4CFT3.DiskQESAngularPrescribedMeanZeroDualCertificate

/-!
# Full exact dual and finite-area inverse endpoint for independent continuous mean-zero states
For every prescribed nonuniform continuous periodic
compact radial state of zero angular mean and explicit
strict smallness (4/27)(2π|ε|M)²<1, there is a unique
actual optimal physical dual current, with positive gap
AE, true finite inverse area, and both inverse weighted
components in L¹. The original exact weak physical
generalized entropy has finite infimum −B(j*)/ε.
The original primal attainment is precisely the
separate L²/closure condition previously proved;
this theorem does not assume or invent it.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_independent_mean_zero_state_optimal_dual_finite_area {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0) {a₀ b₀ a b : ℝ}
    (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→F x=0) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h) {eps : ℝ} (E : 0<eps)
    (T : (4/27)*(2*π*|eps| * M)^2<1):
    let F0:=prescribedMeanZeroPhysicalStateForce C S
    ∃!j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H Q F0 eps j ∧
      (∀k,PhysicalAffineQESDualCertificate H Q F0 eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k) ∧
      (∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x) ∧
      Integrable (actualDualInverseAreaDensity j) diskMeasure ∧
      (∀i:Fin 2,Integrable (actualDualInverseComponent j i) diskMeasure) ∧
      sInf (range (fun u:periodicPhysicalClosure H Q=>actualExactWeakGeneralizedEntropy H Q (actualAffineStateEntropy F0) u eps))=
        -actualWeakAreaDualCost j/eps := by
  dsimp only
  let F0:=prescribedMeanZeroPhysicalStateForce C S
  let k:=compactPhysicalDualCurrent (actual_prescribed_mean_zero_compact_current_data C P Z A L B R O S eps)
  obtain ⟨K,G⟩:=actual_prescribed_mean_zero_strict_dual_certificate C P Z A L B R O S M0 U H Q E T
  obtain ⟨j,J,W⟩:=actual_physical_affine_dual_minimum_exists_unique H Q F0 eps ⟨k,K⟩
  have D:0<1-(4/27)*(2*π*|eps| * M)^2:=sub_pos.mpr T
  have G0:=actual_optimal_dual_positive_gap_of_strict_feasible H Q F0 eps j k J.1 K J.2 D G
  have I:=actual_strict_feasible_optimal_inverse_finite_area H Q F0 eps j k J.1 K J.2 D G
  refine ⟨j,⟨J.1,J.2,G0,I,fun i=>actual_dual_inverse_component_L1_of_finite_area I i,
    actual_affine_physical_generalized_entropy_infimum_eq_dual H Q F0 E j J.1 J.2⟩,?_⟩
  intro w V
  exact W w ⟨V.1,V.2.1⟩

#print axioms actual_independent_mean_zero_state_optimal_dual_finite_area
end AdS4CFT3.DiskQES.Angular
