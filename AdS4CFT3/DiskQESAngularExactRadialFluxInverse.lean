import AdS4CFT3.DiskQESAngularExactWeakAreaForceVector

/-!
# Exact nonlinear radial flux inversion in the physical disk
For p>0 the radial square-root area current is
p d/sqrt(1+t² p d²). It can be inverted for a prescribed
true current J strictly below saturation t² J²/p<1.
The exact inverse is J/(p sqrt(1−t² J²/p)); its actual
weighted energy and slope bounds use this explicit
denominator gap. This is the genuine nonperturbative
radial equation, not the linear Jacobi approximation.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def exactRadialAreaCurrent (t d : ℝ):ℝ :=
  radialWeight t*d/sqrt (1+t^2*radialWeight t*d^2)

def exactRadialCurrentGap (t J : ℝ):ℝ :=
  1-t^2*J^2/radialWeight t

def exactRadialInverseSlope (t J : ℝ):ℝ :=
  J/(radialWeight t*sqrt (exactRadialCurrentGap t J))

theorem exact_radial_current_inverse_energy {t J : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (G : 0<exactRadialCurrentGap t J):
    radialWeight t*(exactRadialInverseSlope t J)^2=J^2/(radialWeight t*exactRadialCurrentGap t J) := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  unfold exactRadialInverseSlope
  rw [div_pow,mul_pow,sq_sqrt G.le]
  field_simp [P.ne',G.ne'] <;>ring

theorem exact_radial_area_root_inverse {t J : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (G : 0<exactRadialCurrentGap t J):
    sqrt (1+t^2*radialWeight t*(exactRadialInverseSlope t J)^2)=
      (sqrt (exactRadialCurrentGap t J))⁻¹ := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have E:1+t^2*radialWeight t*(exactRadialInverseSlope t J)^2=(exactRadialCurrentGap t J)⁻¹:=by
    rw [show t^2*radialWeight t*(exactRadialInverseSlope t J)^2=t^2*(radialWeight t*(exactRadialInverseSlope t J)^2) by ring,
      exact_radial_current_inverse_energy T G]
    have L:radialWeight t*exactRadialCurrentGap t J=radialWeight t-t^2*J^2:=by
      unfold exactRadialCurrentGap
      field_simp [P.ne'] <;>ring
    have K:radialWeight t-t^2*J^2≠0:=L ▸ (mul_pos P G).ne'
    rw [L]
    unfold exactRadialCurrentGap
    field_simp [P.ne',K] <;>ring
  rw [E,Real.sqrt_inv]

theorem exact_radial_current_inverse {t J : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (G : 0<exactRadialCurrentGap t J):
    exactRadialAreaCurrent t (exactRadialInverseSlope t J)=J := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  unfold exactRadialAreaCurrent
  rw [exact_radial_area_root_inverse T G]
  unfold exactRadialInverseSlope
  field_simp [P.ne',(sqrt_pos.mpr G).ne'] <;>ring

theorem exact_radial_inverse_slope_bound {t J δ : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (D : 0<δ) (G : δ≤exactRadialCurrentGap t J):
    |exactRadialInverseSlope t J|≤(|J|/radialWeight t)/sqrt δ := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have S:0<sqrt δ:=sqrt_pos.mpr D
  have H:sqrt δ≤sqrt (exactRadialCurrentGap t J):=sqrt_le_sqrt G
  unfold exactRadialInverseSlope
  rw [abs_div,abs_of_nonneg (mul_nonneg P.le (sqrt_nonneg _)),←div_div]
  exact div_le_div_of_nonneg_left (div_nonneg (abs_nonneg _) P.le) S H

theorem exact_radial_inverse_energy_gap_bound {t J δ : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (D : 0<δ) (G : δ≤exactRadialCurrentGap t J):
    radialWeight t*(exactRadialInverseSlope t J)^2≤(J^2/radialWeight t)/δ := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  rw [exact_radial_current_inverse_energy T (D.trans_le G),←div_div]
  exact div_le_div_of_nonneg_left (div_nonneg (sq_nonneg _) P.le) D G

#print axioms exact_radial_current_inverse
#print axioms exact_radial_inverse_energy_gap_bound
end AdS4CFT3.DiskQES.Angular
