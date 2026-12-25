import AdS4CFT3.DiskQESCovariantRadialJacobiZeroModeAxisFlux

/-! # True radial height coupling is regular after weight division

In the zero-mode Cramer inversion the spatial height terms
appear divided by the physical radial weight. The exact
mixed height/radial coefficients each contain one factor
of sqrt(radialWeight). Dividing that factor gives the
explicit redshift and temporal-slope formulas below,
with no endpoint singularity; both extend continuously
to the actual closed radial chart. This is what controls
the exceptional zero-frequency height at the degenerate
axis despite the genuine Lorentzian mixed coupling.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def radialHeightCouplingOne (t h p a d:ℝ):ℝ :=
  -(redshift h*ang t*a^2*p)/(sqrt d)^3

def radialHeightCouplingThree (t h a d:ℝ):ℝ :=
  (2*d*redshift h*a+(redshift h)^2*ang t*a^3)/(sqrt d)^3

theorem radial_height_coupling_one_exact {t:ℝ} (T:t∈Ioo (0:ℝ) 1) (h p a:ℝ)
    (D:0<radialCovariantDet t h p a):
    radialScaledHessianPair t h p a (scaledNormalBasis 0) (scaledNormalBasis 1)/sqrt (radialWeight t)=
      radialHeightCouplingOne t h p a (radialCovariantDet t h p a):=by
  have A:=ang_pos T
  have W:0<sqrt (ang t):=sqrt_pos.mpr A
  have d:0<sqrt (radialCovariantDet t h p a):=sqrt_pos.mpr D
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst scaledNormalBasis
    radialWeight radialHeightCouplingOne
  norm_num
  rw [sqrt_div A.le,sqrt_sq T.1.le]
  field_simp [T.1.ne',W.ne',d.ne']
  <;> ring

theorem radial_height_coupling_three_exact {t:ℝ} (T:t∈Ioo (0:ℝ) 1) (h p a:ℝ)
    (D:0<radialCovariantDet t h p a):
    radialScaledHessianPair t h p a (scaledNormalBasis 0) (scaledNormalBasis 3)/sqrt (radialWeight t)=
      radialHeightCouplingThree t h a (radialCovariantDet t h p a):=by
  have A:=ang_pos T
  have W:0<sqrt (ang t):=sqrt_pos.mpr A
  have d:0<sqrt (radialCovariantDet t h p a):=sqrt_pos.mpr D
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst scaledNormalBasis
    radialWeight radialHeightCouplingThree
  norm_num
  rw [sqrt_div A.le,sqrt_sq T.1.le]
  field_simp [T.1.ne',W.ne',d.ne']
  <;> ring

def SmallActualCovariantRadialSolution.closedHeightCouplingOne {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):RadialClosedHeight :=
  ⟨fun t=>radialHeightCouplingOne t (S.pair.1.1 t) (S.spaceSlope t) (S.timeSlope t) (S.closedRadialDet t),by
    have H:=S.pair.1.1.continuous
    have P:=S.spaceSlope.continuous
    have A:=S.timeSlope.continuous
    have D:=S.closedRadialDet.continuous
    unfold radialHeightCouplingOne
    apply Continuous.div _ (D.sqrt.pow 3)
    · exact fun t=>pow_ne_zero 3 (sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (S.closed_radial_det_lower t))).ne'
    · unfold redshift ang
      fun_prop⟩

def SmallActualCovariantRadialSolution.closedHeightCouplingThree {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):RadialClosedHeight :=
  ⟨fun t=>radialHeightCouplingThree t (S.pair.1.1 t) (S.timeSlope t) (S.closedRadialDet t),by
    have H:=S.pair.1.1.continuous
    have A:=S.timeSlope.continuous
    have D:=S.closedRadialDet.continuous
    unfold radialHeightCouplingThree
    apply Continuous.div _ (D.sqrt.pow 3)
    · exact fun t=>pow_ne_zero 3 (sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (S.closed_radial_det_lower t))).ne'
    · unfold redshift ang
      fun_prop⟩

theorem SmallActualCovariantRadialSolution.actual_radial_height_coupling_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    S.modeJacobiCoefficient 0 1 t/sqrt (radialWeight t)=S.closedHeightCouplingOne ⟨t,Ioo_subset_Icc_self T⟩ ∧
    S.modeJacobiCoefficient 0 3 t/sqrt (radialWeight t)=S.closedHeightCouplingThree ⟨t,Ioo_subset_Icc_self T⟩:=by
  have T0:=Ioo_subset_Icc_self T
  have D:S.closedRadialDet ⟨t,T0⟩=
      radialCovariantDet t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
        (radialClosedHeightExtension S.timeSlope t):=by
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,
      radial_closed_height_extension_eq _ T0]
    rfl
  have D0:0<radialCovariantDet t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
      (radialClosedHeightExtension S.timeSlope t):=D ▸ lt_of_lt_of_le (by norm_num) (S.closed_radial_det_lower ⟨t,T0⟩)
  constructor
  · rw [S.mode_jacobi_coefficient_exact 0 1 T,radial_height_coupling_one_exact T _ _ _ D0]
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,
      radial_closed_height_extension_eq _ T0]
    rfl
  · rw [S.mode_jacobi_coefficient_exact 0 3 T,radial_height_coupling_three_exact T _ _ _ D0]
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,
      radial_closed_height_extension_eq _ T0]
    rfl

theorem SmallActualCovariantRadialSolution.actual_height_coupling_uniform_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    |S.modeJacobiCoefficient 0 1 t/sqrt (radialWeight t)|≤‖S.closedHeightCouplingOne‖ ∧
    |S.modeJacobiCoefficient 0 3 t/sqrt (radialWeight t)|≤‖S.closedHeightCouplingThree‖:=by
  obtain ⟨A,B⟩:=S.actual_radial_height_coupling_exact T
  rw [A,B,←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact ⟨ContinuousMap.norm_coe_le_norm _ _,ContinuousMap.norm_coe_le_norm _ _⟩

#print axioms SmallActualCovariantRadialSolution.actual_height_coupling_uniform_bound
end AdS4CFT3.DiskQES.Covariant
