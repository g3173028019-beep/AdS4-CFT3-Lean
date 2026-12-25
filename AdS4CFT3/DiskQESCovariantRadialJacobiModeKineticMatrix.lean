import AdS4CFT3.DiskQESCovariantRadialJacobiModeHeightCompatibility

/-! # Exact invertible radial two-normal kinetic matrix

At the genuine small radial nonlinear saddle the original
spatial radial kinetic coefficient is strictly positive
and the temporal radial coefficient strictly negative.
The exact mixed coefficient remains unrestricted.
Consequently the coupled 2×2 radial kinetic determinant
is strictly negative at every physical interior depth.
This is the actual nondegenerate principal radial system,
not a replacement positive-definite Euclidean matrix.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_scaled_basis_spatial_lower {t h p a:ℝ} (T:t∈Ioo (0:ℝ) 1)
    (H:|h|≤1/16) (P:|p|≤t^2/8) (A:|a|≤t^2/4):
    (1/2:ℝ)≤radialScaledHessianPair t h p a (scaledNormalBasis 1) (scaledNormalBasis 1):=by
  have E:=radial_scaled_spatial_block_lower T H P A (scaledNormalBasis 1)
  have Z:scaledSpatialJet (scaledNormalBasis 1)=scaledNormalBasis 1:=by
    funext i
    fin_cases i <;> norm_num [scaledSpatialJet,scaledNormalBasis]
  simp only [Z] at E
  norm_num [scaledNormalBasis] at E
  linarith only [E]

theorem radial_scaled_basis_temporal_upper {t h p a:ℝ} (T:t∈Ioo (0:ℝ) 1)
    (H:|h|≤1/16) (P:|p|≤t^2/8) (A:|a|≤t^2/4):
    radialScaledHessianPair t h p a (scaledNormalBasis 3) (scaledNormalBasis 3)≤ -(1/3:ℝ):=by
  have E:=radial_scaled_temporal_block_negative_lower T H P A (scaledNormalBasis 3)
  have Z:scaledTemporalJet (scaledNormalBasis 3)=scaledNormalBasis 3:=by
    funext i
    fin_cases i <;> norm_num [scaledTemporalJet,scaledNormalBasis]
  simp only [Z] at E
  norm_num [scaledNormalBasis] at E
  linarith only [E]

def SmallActualCovariantRadialSolution.modeJacobiCoefficient {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5) (t:ℝ):ℝ:=
  S.actualJacobiCoefficient i j (t,0)

theorem SmallActualCovariantRadialSolution.mode_jacobi_coefficient_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5):Continuous (S.modeJacobiCoefficient i j):=
  radial_closed_height_extension_continuous _

theorem SmallActualCovariantRadialSolution.mode_jacobi_coefficient_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    S.modeJacobiCoefficient i j t=radialScaledHessianPair t (S.height t)
      (radialClosedHeightExtension S.spaceSlope t) (radialClosedHeightExtension S.timeSlope t)
      (scaledNormalBasis i) (scaledNormalBasis j):=
  S.actual_jacobi_coefficient_exact i j (x:=(t,0)) T

theorem SmallActualCovariantRadialSolution.mode_kinetic_coefficient_sign {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    (1/2:ℝ)≤S.modeJacobiCoefficient 1 1 t ∧ S.modeJacobiCoefficient 3 3 t≤ -(1/3:ℝ):=by
  have T0:=Ioo_subset_Icc_self T
  have H:|S.height t|≤1/16:=by
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T0]
    exact (radial_small_box_bounds S.pair ⟨t,T0⟩).1
  obtain ⟨P,A⟩:=S.actual_slope_bounds ⟨t,T0⟩
  have P0:|radialClosedHeightExtension S.spaceSlope t|≤t^2/8:=by
    rw [radial_closed_height_extension_eq _ T0];exact P
  have A0:|radialClosedHeightExtension S.timeSlope t|≤t^2/4:=by
    rw [radial_closed_height_extension_eq _ T0];exact A
  rw [S.mode_jacobi_coefficient_exact 1 1 T,S.mode_jacobi_coefficient_exact 3 3 T]
  exact ⟨radial_scaled_basis_spatial_lower T H P0 A0,radial_scaled_basis_temporal_upper T H P0 A0⟩

def SmallActualCovariantRadialSolution.radialKineticEntry {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5) (t:ℝ):ℝ :=
  radialWeight t*S.modeJacobiCoefficient i j t

def SmallActualCovariantRadialSolution.radialKineticHeightEntry {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (j:Fin 5) (t:ℝ):ℝ :=
  sqrt (radialWeight t)*S.modeJacobiCoefficient 0 j t

def SmallActualCovariantRadialSolution.radialKineticDet {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t:ℝ):ℝ :=
  S.radialKineticEntry 1 1 t*S.radialKineticEntry 3 3 t-(S.radialKineticEntry 1 3 t)^2

theorem SmallActualCovariantRadialSolution.radial_kinetic_entries_sign {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    0<S.radialKineticEntry 1 1 t ∧ S.radialKineticEntry 3 3 t<0:=by
  obtain ⟨A,B⟩:=S.mode_kinetic_coefficient_sign T
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  exact ⟨mul_pos P (lt_of_lt_of_le (by norm_num) A),mul_neg_of_pos_of_neg P (lt_of_le_of_lt B (by norm_num))⟩

theorem SmallActualCovariantRadialSolution.radial_kinetic_det_negative {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    S.radialKineticDet t<0:=by
  obtain ⟨A,B⟩:=S.radial_kinetic_entries_sign T
  unfold SmallActualCovariantRadialSolution.radialKineticDet
  exact lt_of_le_of_lt (sub_le_self _ (sq_nonneg _)) (mul_neg_of_pos_of_neg A B)

theorem SmallActualCovariantRadialSolution.radial_kinetic_entry_symmetric {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    S.radialKineticEntry i j t=S.radialKineticEntry j i t:=by
  unfold SmallActualCovariantRadialSolution.radialKineticEntry
  rw [S.mode_jacobi_coefficient_exact i j T,S.mode_jacobi_coefficient_exact j i T,
    radial_scaled_hessian_symmetric _ _ _ _ (scaledNormalBasis i) (scaledNormalBasis j)]

#print axioms SmallActualCovariantRadialSolution.radial_kinetic_det_negative
end AdS4CFT3.DiskQES.Covariant
