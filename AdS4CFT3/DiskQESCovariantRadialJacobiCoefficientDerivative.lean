import AdS4CFT3.DiskQESCovariantRadialJacobiModeStrongFlux
import AdS4CFT3.DiskQESCovariantRadialJacobiNormalizedKineticInverse

/-! # Actual interior differentiability of the radial Jacobi coefficients

The real small nonlinear background has differentiable
height and both radial normal slopes on the true open
physical chart. Its determinant is strictly positive.
Consequently the literal normalized second variation
matrix, and its bounded nondegenerate normalized radial
inverse, are genuinely differentiable there. This is
derived from the actual geometric coefficients, not an
extra smoothness assumption on the background.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_scaled_hessian_differentiable_at {h p a:ℝ→ℝ} {t:ℝ}
    (T:t∈Ioo (0:ℝ) 1) (H:DifferentiableAt ℝ h t) (P:DifferentiableAt ℝ p t)
    (A:DifferentiableAt ℝ a t) (D:0<radialCovariantDet t (h t) (p t) (a t))
    (x y:ScaledNormalJet):
    DifferentiableAt ℝ (fun s=>radialScaledHessianPair s (h s) (p s) (a s) x y) t:=by
  let d:=fun s=>radialCovariantDet s (h s) (p s) (a s)
  have U:DifferentiableAt ℝ ang t:=by unfold ang;fun_prop
  have R:DifferentiableAt ℝ (fun s=>redshift (h s)) t:=by unfold redshift;fun_prop
  have A0:DifferentiableAt ℝ (fun s=>sqrt (ang s)) t:=U.sqrt (ang_pos T).ne'
  have DD:DifferentiableAt ℝ d t:=by
    unfold d
    simp_rw [radial_covariant_det_formula]
    fun_prop
  have SD:DifferentiableAt ℝ (fun s=>sqrt (d s)) t:=DD.sqrt D.ne'
  have F (z:ScaledNormalJet):DifferentiableAt ℝ (fun s=>radialScaledFirst s (h s) (p s) (a s) z) t:=by
    unfold radialScaledFirst
    fun_prop (disch:=exact T.1.ne')
  have Q:DifferentiableAt ℝ (fun s=>radialScaledSecondPair s (h s) (p s) (a s) x y) t:=by
    unfold radialScaledSecondPair
    fun_prop (disch:=first | exact T.1.ne' | exact pow_ne_zero _ T.1.ne')
  change DifferentiableAt ℝ (fun s=>(d s*radialScaledSecondPair s (h s) (p s) (a s) x y-
    radialScaledFirst s (h s) (p s) (a s) x*radialScaledFirst s (h s) (p s) (a s) y)/(sqrt (d s))^3) t
  exact ((DD.mul Q).sub ((F x).mul (F y))).div (SD.pow 3) (pow_ne_zero _ (sqrt_pos.mpr D).ne')

theorem SmallActualCovariantRadialSolution.mode_jacobi_coefficient_differentiable_at {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (S.modeJacobiCoefficient i j) t:=by
  have D:0<radialCovariantDet t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
      (radialClosedHeightExtension S.timeSlope t):=by
    have E:=S.actual_inverse T
    rw [(S.height_derivatives T).1.deriv,(S.height_derivatives T).2.deriv] at E
    exact E.1
  have R:=radial_scaled_hessian_differentiable_at T (S.height_derivatives T).1.differentiableAt
    (S.slopes_differentiable T).1 (S.slopes_differentiable T).2 D (scaledNormalBasis i) (scaledNormalBasis j)
  apply R.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with z Z
  exact S.mode_jacobi_coefficient_exact i j Z

theorem SmallActualCovariantRadialSolution.normalized_kinetic_inverse_coefficient_differentiable_at {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (S.normalizedKineticInverseCoefficient i j) t:=by
  have C (i j:Fin 5):DifferentiableAt ℝ (S.modeJacobiCoefficient i j) t:=S.mode_jacobi_coefficient_differentiable_at i j T
  have D:DifferentiableAt ℝ S.normalizedKineticDet t:=
    ((C 1 1).mul (C 3 3)).sub ((C 1 3).pow 2)
  exact (C i j).div D ((S.normalized_kinetic_det_upper T).trans_lt (by norm_num)).ne

theorem SmallActualCovariantRadialSolution.normalized_classical_rhs_differentiable_at {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {v w:ℝ→ℝ} {t:ℝ} (T:t∈Ioo (0:ℝ) 1)
    (V:DifferentiableAt ℝ v t) (P:DifferentiableAt ℝ (S.classicalModeSpatialFlux v w) t)
    (Q:DifferentiableAt ℝ (S.classicalModeTemporalFlux v w) t) (i:Fin 2):
    DifferentiableAt ℝ (S.normalizedClassicalFluxRHS i v w) t:=by
  have R:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have RD: DifferentiableAt ℝ radialWeight t:=(jacobi_radial_weight_d T).differentiableAt
  have SD:DifferentiableAt ℝ (fun s=>sqrt (radialWeight s)) t:=RD.sqrt R.ne'
  have C (j:Fin 5):DifferentiableAt ℝ (fun s=>S.modeJacobiCoefficient 0 j s/sqrt (radialWeight s)*v s) t:=
    ((S.mode_jacobi_coefficient_differentiable_at 0 j T).div SD (sqrt_pos.mpr R).ne').mul V
  by_cases I:i=0
  · have E:S.normalizedClassicalFluxRHS i v w=
        S.classicalModeSpatialFlux v w/radialWeight-
          (fun s=>S.modeJacobiCoefficient 0 1 s/sqrt (radialWeight s)*v s):=by
      funext s
      unfold SmallActualCovariantRadialSolution.normalizedClassicalFluxRHS
      rw [if_pos I]
      rfl
    rw [E]
    exact (P.div RD R.ne').sub (C 1)
  · have E:S.normalizedClassicalFluxRHS i v w=
        S.classicalModeTemporalFlux v w/radialWeight-
          (fun s=>S.modeJacobiCoefficient 0 3 s/sqrt (radialWeight s)*v s):=by
      funext s
      unfold SmallActualCovariantRadialSolution.normalizedClassicalFluxRHS
      rw [if_neg I]
      rfl
    rw [E]
    exact (Q.div RD R.ne').sub (C 3)

#print axioms SmallActualCovariantRadialSolution.normalized_kinetic_inverse_coefficient_differentiable_at
end AdS4CFT3.DiskQES.Covariant
