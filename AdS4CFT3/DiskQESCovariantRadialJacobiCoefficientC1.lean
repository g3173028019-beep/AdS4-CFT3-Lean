import AdS4CFT3.DiskQESCovariantRadialJacobiBackgroundC1

/-! # Genuine C¹ actual coupled Jacobi coefficient functions

The original radial nonlinear background slopes are C¹
on the actual open chart. The strictly positive original
Lorentzian determinant, all physical weights, and actual
redshift factors therefore yield C¹ normalized Hessian
coefficients and C¹ nondegenerate normalized kinetic
inverse coefficients there. The original normalized
flux right-hand side retains this regularity whenever
the actual height and the two true fluxes are C¹.
-/
noncomputable section
open Real Set
open scoped ContDiff
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_scaled_hessian_C1 {h p a:ℝ→ℝ}
    (H:ContDiffOn ℝ 1 h (Ioo (0:ℝ) 1))
    (P:ContDiffOn ℝ 1 p (Ioo (0:ℝ) 1))
    (A:ContDiffOn ℝ 1 a (Ioo (0:ℝ) 1))
    (D:∀t∈Ioo (0:ℝ) 1,0<radialCovariantDet t (h t) (p t) (a t)) (x y:ScaledNormalJet):
    ContDiffOn ℝ 1 (fun t=>radialScaledHessianPair t (h t) (p t) (a t) x y) (Ioo (0:ℝ) 1):=by
  let d:=fun t=>radialCovariantDet t (h t) (p t) (a t)
  have U:ContDiffOn ℝ 1 ang (Ioo (0:ℝ) 1):=by unfold ang;fun_prop
  have R:ContDiffOn ℝ 1 (fun t=>redshift (h t)) (Ioo (0:ℝ) 1):=by unfold redshift;fun_prop
  have A0:ContDiffOn ℝ 1 (fun t=>sqrt (ang t)) (Ioo (0:ℝ) 1):=
    U.sqrt (fun t T=>(ang_pos T).ne')
  have DD:ContDiffOn ℝ 1 d (Ioo (0:ℝ) 1):=by
    unfold d
    simp_rw [radial_covariant_det_formula]
    fun_prop
  have SD:ContDiffOn ℝ 1 (fun t=>sqrt (d t)) (Ioo (0:ℝ) 1):=
    DD.sqrt (fun t T=>(D t T).ne')
  have F (z:ScaledNormalJet):ContDiffOn ℝ 1 (fun t=>radialScaledFirst t (h t) (p t) (a t) z) (Ioo (0:ℝ) 1):=by
    unfold radialScaledFirst
    fun_prop (disch:=intro t T;exact T.1.ne')
  have Q:ContDiffOn ℝ 1 (fun t=>radialScaledSecondPair t (h t) (p t) (a t) x y) (Ioo (0:ℝ) 1):=by
    unfold radialScaledSecondPair
    fun_prop (disch:=intro t T;first | exact T.1.ne' | exact pow_ne_zero _ T.1.ne')
  change ContDiffOn ℝ 1 (fun t=>(d t*radialScaledSecondPair t (h t) (p t) (a t) x y-
    radialScaledFirst t (h t) (p t) (a t) x*radialScaledFirst t (h t) (p t) (a t) y)/(sqrt (d t))^3) (Ioo (0:ℝ) 1)
  exact ((DD.mul Q).sub ((F x).mul (F y))).div (SD.pow 3) (fun t T=>pow_ne_zero _ (sqrt_pos.mpr (D t T)).ne')

theorem SmallActualCovariantRadialSolution.mode_jacobi_coefficient_C1 {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5):
    ContDiffOn ℝ 1 (S.modeJacobiCoefficient i j) (Ioo (0:ℝ) 1):=by
  have D:∀t∈Ioo (0:ℝ) 1,0<radialCovariantDet t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
      (radialClosedHeightExtension S.timeSlope t):=by
    intro t T
    have E:=S.actual_inverse T
    rw [(S.height_derivatives T).1.deriv,(S.height_derivatives T).2.deriv] at E
    exact E.1
  have Q:=radial_scaled_hessian_C1 S.background_height_C1 S.background_slopes_C1.1 S.background_slopes_C1.2 D
    (scaledNormalBasis i) (scaledNormalBasis j)
  exact Q.congr (fun _ T=>S.mode_jacobi_coefficient_exact i j T)

theorem SmallActualCovariantRadialSolution.normalized_kinetic_inverse_coefficient_C1 {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5):
    ContDiffOn ℝ 1 (S.normalizedKineticInverseCoefficient i j) (Ioo (0:ℝ) 1):=by
  have C (i j:Fin 5):ContDiffOn ℝ 1 (S.modeJacobiCoefficient i j) (Ioo (0:ℝ) 1):=S.mode_jacobi_coefficient_C1 i j
  have D:ContDiffOn ℝ 1 S.normalizedKineticDet (Ioo (0:ℝ) 1):=
    ((C 1 1).mul (C 3 3)).sub ((C 1 3).pow 2)
  exact (C i j).div D (fun t T=>((S.normalized_kinetic_det_upper T).trans_lt (by norm_num)).ne)

theorem radial_weight_C1_interior:ContDiffOn ℝ 1 radialWeight (Ioo (0:ℝ) 1):=by
  unfold radialWeight
  have U:ContDiffOn ℝ 1 ang (Ioo (0:ℝ) 1):=by unfold ang;fun_prop
  exact U.div (contDiffOn_id.pow 2) (fun t T=>pow_ne_zero _ T.1.ne')

theorem SmallActualCovariantRadialSolution.normalized_classical_rhs_C1 {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {v w:ℝ→ℝ}
    (V:ContDiffOn ℝ 1 v (Ioo (0:ℝ) 1)) (P:ContDiffOn ℝ 1 (S.classicalModeSpatialFlux v w) (Ioo (0:ℝ) 1))
    (Q:ContDiffOn ℝ 1 (S.classicalModeTemporalFlux v w) (Ioo (0:ℝ) 1)) (i:Fin 2):
    ContDiffOn ℝ 1 (S.normalizedClassicalFluxRHS i v w) (Ioo (0:ℝ) 1):=by
  have R:∀t∈Ioo (0:ℝ) 1,0<radialWeight t:=fun t T=>div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have SD:ContDiffOn ℝ 1 (fun t=>sqrt (radialWeight t)) (Ioo (0:ℝ) 1):=
    radial_weight_C1_interior.sqrt (fun t T=>(R t T).ne')
  have C (j:Fin 5):ContDiffOn ℝ 1 (fun t=>S.modeJacobiCoefficient 0 j t/sqrt (radialWeight t)*v t) (Ioo (0:ℝ) 1):=
    ((S.mode_jacobi_coefficient_C1 0 j).div SD (fun t T=>(sqrt_pos.mpr (R t T)).ne')).mul V
  by_cases I:i=0
  · have E:S.normalizedClassicalFluxRHS i v w=
        (fun t=>S.classicalModeSpatialFlux v w t/radialWeight t-S.modeJacobiCoefficient 0 1 t/sqrt (radialWeight t)*v t):=by
      funext t
      unfold SmallActualCovariantRadialSolution.normalizedClassicalFluxRHS
      rw [if_pos I]
    rw [E]
    exact (P.div radial_weight_C1_interior (fun t T=>(R t T).ne')).sub (C 1)
  · have E:S.normalizedClassicalFluxRHS i v w=
        (fun t=>S.classicalModeTemporalFlux v w t/radialWeight t-S.modeJacobiCoefficient 0 3 t/sqrt (radialWeight t)*v t):=by
      funext t
      unfold SmallActualCovariantRadialSolution.normalizedClassicalFluxRHS
      rw [if_neg I]
    rw [E]
    exact (Q.div radial_weight_C1_interior (fun t T=>(R t T).ne')).sub (C 3)

#print axioms SmallActualCovariantRadialSolution.normalized_kinetic_inverse_coefficient_C1
end AdS4CFT3.DiskQES.Covariant
