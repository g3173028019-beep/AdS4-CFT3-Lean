import AdS4CFT3.DiskQESCovariantRadialJacobiMatrix
import AdS4CFT3.DiskQESCovariantRadialSmallGlobalPrimitive

/-! # Actual bounded nonlinear Jacobi coefficients on the closed physical chart

The apparently singular temporal slope divided by t is
regular for the actual small-source solution, by its exact
normalized Hamilton inverse with a genuine t² factor. Extend
the weighted Hessian coefficients continuously to the closed
physical interval (not by an arbitrary cap). Thus every true
five-component Jacobi matrix entry is a genuinely bounded
measurable coefficient on the actual physical disk, suitable
for the full weighted L² weak linearized response.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def radialClosedLinearWeight : RadialClosedHeight :=
  ⟨fun t=>(t:ℝ)/(1+(t:ℝ)),continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
    (fun t=>by have T:=t.2.1;change 1+(t:ℝ)≠0;linarith only [T])⟩

def SmallActualCovariantRadialSolution.timeSlopeOverDepth {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):RadialClosedHeight :=
  ⟨fun t=>radialClosedLinearWeight t*radialInverseRedshift (S.pair.1.1 t)*S.timeNorm t/
    sqrt (radialSmallGapMap S.pair S.timeNorm t),by
      have W:=radialClosedLinearWeight.continuous
      have H:=S.pair.1.1.continuous
      have T:=S.timeNorm.continuous
      have R:Continuous (fun t=>radialInverseRedshift (S.pair.1.1 t)):=by unfold radialInverseRedshift;fun_prop
      exact ((W.mul R).mul T).div ((radialSmallGapMap S.pair S.timeNorm).continuous.sqrt)
        (fun t=>(sqrt_pos.mpr (radial_small_gap_map_pos S.pair S.timeNorm t)).ne')⟩

theorem SmallActualCovariantRadialSolution.time_slope_over_depth_eq {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    S.timeSlopeOverDepth ⟨t,Ioo_subset_Icc_self T⟩=
      S.timeSlope ⟨t,Ioo_subset_Icc_self T⟩/t := by
  let T0:=Ioo_subset_Icc_self T
  let z:RadialClosedChart:=⟨t,T0⟩
  let h:=S.pair.1.1 z
  let y:=S.pair.1.2 z
  let k:=S.timeNorm z
  have A:1+t≠0:=by linarith only [T.1]
  have G:sqrt (radialNormalizedGap t h y k)≠0:=(sqrt_pos.mpr (radial_small_gap_map_pos S.pair S.timeNorm z)).ne'
  change t/(1+t)*radialInverseRedshift h*k/sqrt (radialNormalizedGap t h y k)=
    (t^2/(1+t)*radialInverseRedshift h*k/sqrt (radialNormalizedGap t h y k))/t
  field_simp [A,G,T.1.ne']
  <;> ring

def SmallActualCovariantRadialSolution.closedRadialDet {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):RadialClosedHeight :=
  ⟨fun t=>radialCovariantDet t (S.pair.1.1 t) (S.spaceSlope t) (S.timeSlope t),by
    simp_rw [radial_covariant_det_formula]
    have H:=S.pair.1.1.continuous
    have P:=S.spaceSlope.continuous
    have A:=S.timeSlope.continuous
    unfold redshift ang
    fun_prop⟩

theorem SmallActualCovariantRadialSolution.closed_radial_det_lower {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : RadialClosedChart):
    (7/8:ℝ)≤S.closedRadialDet t := by
  have T:=t.2
  have D2:(t:ℝ)^2≤1:=by simpa using pow_le_pow_left₀ T.1 T.2 2
  have V:0≤ang t:=by unfold ang;linarith only [D2]
  have V1:ang t≤1:=by unfold ang;linarith only [sq_nonneg (t:ℝ)]
  have A:=S.closed_time_rate_bound t
  have H:= (radial_small_box_bounds S.pair t).1
  obtain ⟨R0,R1⟩:=radial_small_redshift_bound H
  have A0:(S.timeSlope t)^2≤(1/4:ℝ)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) A 2
  have F: redshift (S.pair.1.1 t)*ang t*(S.timeSlope t)^2≤1/8:=by
    have E:=mul_le_mul V1 A0 (sq_nonneg _) zero_le_one
    nlinarith only [mul_le_mul R1 E (mul_nonneg V (sq_nonneg _)) (by norm_num : 0≤(2:ℝ))]
  change (7/8:ℝ)≤radialCovariantDet t (S.pair.1.1 t) (S.spaceSlope t) (S.timeSlope t)
  rw [radial_covariant_det_formula]
  linarith only [F,mul_nonneg V (sq_nonneg (S.spaceSlope t))]

def SmallActualCovariantRadialSolution.closedScaledFirst {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (x : ScaledNormalJet):RadialClosedHeight :=
  ⟨fun t=>sqrt (ang t)*S.spaceSlope t*x 1+
    redshift (S.pair.1.1 t)*ang t*S.timeSlope t*S.timeSlopeOverDepth t*x 0-
    redshift (S.pair.1.1 t)*sqrt (ang t)*S.timeSlope t*x 3,by
      have H:=S.pair.1.1.continuous
      have P:=S.spaceSlope.continuous
      have A:=S.timeSlope.continuous
      have R:=S.timeSlopeOverDepth.continuous
      unfold redshift ang
      fun_prop⟩

def SmallActualCovariantRadialSolution.closedScaledSecondPair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (x y : ScaledNormalJet):RadialClosedHeight :=
  ⟨fun t=>x 1*y 1+x 2*y 2-redshift (S.pair.1.1 t)*(x 3*y 3+x 4*y 4+
      ang t*(S.spaceSlope t*x 4-S.timeSlope t*x 2)*(S.spaceSlope t*y 4-S.timeSlope t*y 2))+
    2*redshift (S.pair.1.1 t)*sqrt (ang t)*S.timeSlopeOverDepth t*(x 0*y 3+y 0*x 3)-
    2*redshift (S.pair.1.1 t)*ang t*(S.timeSlopeOverDepth t)^2*x 0*y 0,by
      have H:=S.pair.1.1.continuous
      have P:=S.spaceSlope.continuous
      have A:=S.timeSlope.continuous
      have R:=S.timeSlopeOverDepth.continuous
      unfold redshift ang
      fun_prop⟩

def SmallActualCovariantRadialSolution.closedScaledHessianPair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (x y : ScaledNormalJet):RadialClosedHeight :=
  ⟨fun t=>(S.closedRadialDet t*S.closedScaledSecondPair x y t-
      S.closedScaledFirst x t*S.closedScaledFirst y t)/(sqrt (S.closedRadialDet t))^3,by
    have D:=S.closedRadialDet.continuous
    have Q:=(S.closedScaledSecondPair x y).continuous
    have F:=(S.closedScaledFirst x).continuous
    have G:=(S.closedScaledFirst y).continuous
    apply ((D.mul Q).sub (F.mul G)).div (D.sqrt.pow 3)
    exact fun t=>pow_ne_zero _ (sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (S.closed_radial_det_lower t))).ne'⟩

theorem SmallActualCovariantRadialSolution.closed_scaled_first_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (x : ScaledNormalJet):
    S.closedScaledFirst x ⟨t,Ioo_subset_Icc_self T⟩=
      radialScaledFirst t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
        (radialClosedHeightExtension S.timeSlope t) x := by
  have T0:=Ioo_subset_Icc_self T
  unfold radialScaledFirst SmallActualCovariantRadialSolution.height
  rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0]
  let z:RadialClosedChart:=⟨t,T0⟩
  change sqrt (ang t)*S.spaceSlope z*x 1+
      redshift (S.pair.1.1 z)*ang t*S.timeSlope z*S.timeSlopeOverDepth z*x 0-
      redshift (S.pair.1.1 z)*sqrt (ang t)*S.timeSlope z*x 3=_
  rw [S.time_slope_over_depth_eq T]
  ring

theorem SmallActualCovariantRadialSolution.closed_scaled_second_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (x y : ScaledNormalJet):
    S.closedScaledSecondPair x y ⟨t,Ioo_subset_Icc_self T⟩=
      radialScaledSecondPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
        (radialClosedHeightExtension S.timeSlope t) x y := by
  have T0:=Ioo_subset_Icc_self T
  unfold radialScaledSecondPair SmallActualCovariantRadialSolution.height
  rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0]
  let z:RadialClosedChart:=⟨t,T0⟩
  change x 1*y 1+x 2*y 2-redshift (S.pair.1.1 z)*(x 3*y 3+x 4*y 4+
      ang t*(S.spaceSlope z*x 4-S.timeSlope z*x 2)*(S.spaceSlope z*y 4-S.timeSlope z*y 2))+
    2*redshift (S.pair.1.1 z)*sqrt (ang t)*S.timeSlopeOverDepth z*(x 0*y 3+y 0*x 3)-
    2*redshift (S.pair.1.1 z)*ang t*(S.timeSlopeOverDepth z)^2*x 0*y 0=_
  rw [S.time_slope_over_depth_eq T]
  ring

theorem SmallActualCovariantRadialSolution.closed_scaled_hessian_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (x y : ScaledNormalJet):
    S.closedScaledHessianPair x y ⟨t,Ioo_subset_Icc_self T⟩=
      radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
        (radialClosedHeightExtension S.timeSlope t) x y := by
  have T0:=Ioo_subset_Icc_self T
  have D:S.closedRadialDet ⟨t,T0⟩=
      radialCovariantDet t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
        (radialClosedHeightExtension S.timeSlope t):=by
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0]
    rfl
  change (S.closedRadialDet ⟨t,T0⟩*S.closedScaledSecondPair x y ⟨t,T0⟩-
    S.closedScaledFirst x ⟨t,T0⟩*S.closedScaledFirst y ⟨t,T0⟩)/(sqrt (S.closedRadialDet ⟨t,T0⟩))^3=_
  rw [D,S.closed_scaled_second_exact T,S.closed_scaled_first_exact T,S.closed_scaled_first_exact T]
  rfl

def SmallActualCovariantRadialSolution.actualJacobiCoefficient {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j : Fin 5) (x : ℝ×ℝ):ℝ:=
  radialClosedHeightExtension (S.closedScaledHessianPair (scaledNormalBasis i) (scaledNormalBasis j)) x.1

theorem SmallActualCovariantRadialSolution.actual_jacobi_coefficient_measurable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j : Fin 5):
    Measurable (S.actualJacobiCoefficient i j):=
  (radial_closed_height_extension_continuous _).measurable.comp measurable_fst

theorem SmallActualCovariantRadialSolution.actual_jacobi_coefficient_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j : Fin 5) (x : ℝ×ℝ):
    ‖S.actualJacobiCoefficient i j x‖≤‖S.closedScaledHessianPair (scaledNormalBasis i) (scaledNormalBasis j)‖ :=
  radial_closed_height_extension_bound _ _

theorem SmallActualCovariantRadialSolution.actual_jacobi_coefficient_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j : Fin 5) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    S.actualJacobiCoefficient i j x=radialScaledHessianPair x.1 (S.height x.1)
      (radialClosedHeightExtension S.spaceSlope x.1) (radialClosedHeightExtension S.timeSlope x.1)
      (scaledNormalBasis i) (scaledNormalBasis j) := by
  unfold SmallActualCovariantRadialSolution.actualJacobiCoefficient
  rw [radial_closed_height_extension_eq _ (Ioo_subset_Icc_self X)]
  exact S.closed_scaled_hessian_exact X _ _

#print axioms SmallActualCovariantRadialSolution.actual_jacobi_coefficient_exact
end AdS4CFT3.DiskQES.Covariant
