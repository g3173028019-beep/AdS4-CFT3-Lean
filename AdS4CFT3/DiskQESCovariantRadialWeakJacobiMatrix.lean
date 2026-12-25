import AdS4CFT3.DiskQESCovariantRadialJacobiCoefficients
import AdS4CFT3.DiskQESCovariantWeakNormalComponents

/-! # Actual measured five-component Lorentzian Jacobi bilinear form

Each exact radial-background Hessian coefficient is a genuine
bounded L² multiplier. Combining these with the actual height
reconstruction and four physical weighted gradient projections
produces a continuous bilinear form on the true completed
two-normal periodic Hilbert space. The finite matrix integral
is proved exactly, with a sign on temporal test entries
available for the coercive weak saddle formulation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

abbrev SmallRadialWeakNormal {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):=
  WeakNormalHilbert S.finite_graphs.1 S.finite_graphs.2.2.1

def SmallActualCovariantRadialSolution.jacobiComponent {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i : Fin 5):
    SmallRadialWeakNormal S→L[ℝ] DiskGradientL2 :=
  weakNormalComponent S.finite_graphs.1 S.finite_graphs.2.2.1 i

def SmallActualCovariantRadialSolution.jacobiPointJet {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : SmallRadialWeakNormal S) (x : ℝ×ℝ):ScaledNormalJet :=
  fun i=>S.jacobiComponent i u x

def SmallActualCovariantRadialSolution.jacobiMultiplier {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j : Fin 5):DiskGradientL2→L[ℝ] DiskGradientL2 :=
  diskBoundedMultiplier (S.actual_jacobi_coefficient_measurable i j)
    (ae_of_all _ (S.actual_jacobi_coefficient_bound i j))

def SmallActualCovariantRadialSolution.jacobiMatrixForm {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (σ : Fin 5→ℝ):
    SmallRadialWeakNormal S→L[ℝ] SmallRadialWeakNormal S→L[ℝ] ℝ :=
  ∑i:Fin 5,∑j:Fin 5,σ j •
    (innerSL ℝ (E:=DiskGradientL2)).bilinearComp ((S.jacobiMultiplier i j).comp (S.jacobiComponent i))
      (S.jacobiComponent j)

def SmallActualCovariantRadialSolution.jacobiMatrixDensity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (σ : Fin 5→ℝ)
    (u v : SmallRadialWeakNormal S) (x : ℝ×ℝ):ℝ :=
  ∑i:Fin 5,∑j:Fin 5,σ j*(S.actualJacobiCoefficient i j x*S.jacobiComponent i u x*S.jacobiComponent j v x)

theorem SmallActualCovariantRadialSolution.jacobi_matrix_term_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (σ : Fin 5→ℝ)
    (u v : SmallRadialWeakNormal S) (i j : Fin 5):
    Integrable (fun x=>σ j*(S.actualJacobiCoefficient i j x*S.jacobiComponent i u x*S.jacobiComponent j v x)) diskMeasure :=
  (disk_bounded_multiplier_inner_integrable (S.actual_jacobi_coefficient_measurable i j)
    (ae_of_all _ (S.actual_jacobi_coefficient_bound i j)) (S.jacobiComponent i u) (S.jacobiComponent j v)).const_mul (σ j)

theorem SmallActualCovariantRadialSolution.jacobi_matrix_density_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (σ : Fin 5→ℝ) (u v : SmallRadialWeakNormal S):
    Integrable (S.jacobiMatrixDensity σ u v) diskMeasure :=
  integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>S.jacobi_matrix_term_integrable σ u v i j))

theorem SmallActualCovariantRadialSolution.jacobi_matrix_form_integral {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (σ : Fin 5→ℝ) (u v : SmallRadialWeakNormal S):
    S.jacobiMatrixForm σ u v=∫x,S.jacobiMatrixDensity σ u v x ∂diskMeasure := by
  unfold SmallActualCovariantRadialSolution.jacobiMatrixForm SmallActualCovariantRadialSolution.jacobiMatrixDensity
  simp only [FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>S.jacobi_matrix_term_integrable σ u v i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _=>S.jacobi_matrix_term_integrable σ u v i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  congr 1
  exact disk_bounded_multiplier_inner_integral (S.actual_jacobi_coefficient_measurable i j)
    (ae_of_all _ (S.actual_jacobi_coefficient_bound i j)) (S.jacobiComponent i u) (S.jacobiComponent j v)

def temporalTestSign (j : Fin 5):ℝ:=if j.val<3 then 1 else -1

theorem scaled_time_flip_component (x : ScaledNormalJet) (j : Fin 5):
    scaledTimeFlip x j=temporalTestSign j*x j := by
  unfold scaledTimeFlip temporalTestSign
  split <;> simp

def SmallActualCovariantRadialSolution.signedWeakJacobi {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    SmallRadialWeakNormal S→L[ℝ] SmallRadialWeakNormal S→L[ℝ] ℝ :=
  S.jacobiMatrixForm temporalTestSign

theorem SmallActualCovariantRadialSolution.signed_weak_jacobi_density_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u v : SmallRadialWeakNormal S) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    S.jacobiMatrixDensity temporalTestSign u v x=
      radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
        (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x) (scaledTimeFlip (S.jacobiPointJet v x)) := by
  rw [radial_scaled_hessian_matrix_expand]
  unfold SmallActualCovariantRadialSolution.jacobiMatrixDensity
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [S.actual_jacobi_coefficient_exact i j X,scaled_time_flip_component]
  unfold SmallActualCovariantRadialSolution.jacobiPointJet
  ring

theorem SmallActualCovariantRadialSolution.signed_weak_jacobi_integral {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u v : SmallRadialWeakNormal S):
    S.signedWeakJacobi u v=∫x,
      radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
        (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x) (scaledTimeFlip (S.jacobiPointJet v x)) ∂diskMeasure := by
  unfold SmallActualCovariantRadialSolution.signedWeakJacobi
  rw [S.jacobi_matrix_form_integral]
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  exact S.signed_weak_jacobi_density_exact u v X

theorem SmallActualCovariantRadialSolution.signed_weak_jacobi_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u v : SmallRadialWeakNormal S):
    Integrable (fun x=>radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x) (scaledTimeFlip (S.jacobiPointJet v x))) diskMeasure := by
  apply (S.jacobi_matrix_density_integrable temporalTestSign u v).congr
  filter_upwards [ae_actual_depth] with x X
  exact S.signed_weak_jacobi_density_exact u v X

#print axioms SmallActualCovariantRadialSolution.signed_weak_jacobi_integral
end AdS4CFT3.DiskQES.Covariant
