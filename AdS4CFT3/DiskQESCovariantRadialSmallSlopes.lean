import AdS4CFT3.DiskQESCovariantRadialSmallLipschitz

/-! # Closed-box estimates for true radial Hamilton slopes

The exact inverse slope maps are weighted by t². At frozen
temporal current |k|≤1/16 the spatial slope Lipschitz constant
is at most (9/4)t² and the temporal one at most t². Integrating
from the actual UV boundary turns the first constant into 3/4;
the time-induced backreaction is still smaller.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_small_slope_bounds {t h y k : ℝ} (T : t∈Icc (0:ℝ) 1)
    (H : |h|≤1/16) (Y : |y|≤1/16) (K : |k|≤1/16):
    |radialNormalizedSpatial t h y k|≤t^2/8 ∧
    |radialNormalizedTemporal t h y k|≤t^2/4 := by
  obtain ⟨W0,W1,_,_⟩:=radial_normalized_weight_bounds T
  obtain ⟨R0,R1⟩:=radial_inverse_redshift_small H
  have G:(1/4:ℝ)≤radialNormalizedGap t h y k:=
    (by norm_num : (1/4:ℝ)≤3/4).trans (radial_normalized_gap_spatial_bound T (Y.trans (by norm_num)))
  obtain ⟨Q0,Q1,_⟩:=radial_small_inverse_sqrt_control G G
  constructor
  · unfold radialNormalizedSpatial
    rw [div_eq_mul_inv,abs_mul,abs_mul,abs_of_nonneg W0,abs_of_nonneg Q0]
    have L:radialSlopeWeight t*|y|≤t^2*(1/16):=mul_le_mul W1 Y (abs_nonneg _) (sq_nonneg _)
    nlinarith only [mul_le_mul L Q1 Q0 (by positivity : 0≤t^2*(1/16:ℝ))]
  · unfold radialNormalizedTemporal
    rw [div_eq_mul_inv,abs_mul,abs_mul,abs_mul,abs_of_nonneg W0,abs_of_pos R0,abs_of_nonneg Q0]
    have L:radialSlopeWeight t*radialInverseRedshift h≤t^2*2:=mul_le_mul W1 R1 R0.le (sq_nonneg _)
    have L1:radialSlopeWeight t*radialInverseRedshift h*|k|≤t^2*2*(1/16):=
      mul_le_mul L K (abs_nonneg _) (by positivity)
    nlinarith only [mul_le_mul L1 Q1 Q0 (by positivity : 0≤t^2*2*(1/16:ℝ))]

theorem radial_small_slope_lipschitz {t h h' y y' k d : ℝ} (T : t∈Icc (0:ℝ) 1)
    (H : |h|≤1/16) (H' : |h'|≤1/16) (Y : |y|≤1/16) (Y' : |y'|≤1/16) (K : |k|≤1/16)
    (D : |h-h'|≤d) (E : |y-y'|≤d):
    |radialNormalizedSpatial t h y k-radialNormalizedSpatial t h' y' k|≤(9/4)*t^2*d ∧
    |radialNormalizedTemporal t h y k-radialNormalizedTemporal t h' y' k|≤t^2*d := by
  obtain ⟨W0,W1,_,_⟩:=radial_normalized_weight_bounds T
  obtain ⟨R0,R1⟩:=radial_inverse_redshift_small H
  obtain ⟨R0',R1'⟩:=radial_inverse_redshift_small H'
  have d0:0≤d:=(abs_nonneg _).trans D
  let q:=(sqrt (radialNormalizedGap t h y k))⁻¹
  let q':=(sqrt (radialNormalizedGap t h' y' k))⁻¹
  have q0:0≤q:=inv_nonneg.mpr (sqrt_nonneg _)
  obtain ⟨q1,q1',Q⟩:=radial_small_inverse_gap_control T H H' Y Y' K D E
  have q2: q≤2:=q1
  have Q0:|q-q'|≤(9/16)*d:=Q
  have R:|radialInverseRedshift h-radialInverseRedshift h'|≤4*d:=
    (radial_inverse_redshift_small_lipschitz H H').trans (mul_le_mul_of_nonneg_left D (by norm_num))
  constructor
  · unfold radialNormalizedSpatial
    change |radialSlopeWeight t*y*q-radialSlopeWeight t*y'*q'|≤(9/4)*t^2*d
    rw [show radialSlopeWeight t*y*q-radialSlopeWeight t*y'*q'=
      radialSlopeWeight t*((y-y')*q+y'*(q-q')) by ring,abs_mul,abs_of_nonneg W0]
    have B:|(y-y')*q|≤d*2:=by
      rw [abs_mul,abs_of_nonneg q0]
      exact mul_le_mul E q2 q0 d0
    have C:|y'*(q-q')|≤(1/16)*((9/16)*d):=by
      rw [abs_mul]
      exact mul_le_mul Y' Q0 (abs_nonneg _) (by norm_num)
    have J:|(y-y')*q+y'*(q-q')|≤(9/4)*d:=
      (abs_add_le _ _).trans (by linarith only [B,C,d0])
    nlinarith only [mul_le_mul W1 J (abs_nonneg _) (sq_nonneg t)]
  · unfold radialNormalizedTemporal
    change |radialSlopeWeight t*radialInverseRedshift h*k*q-
      radialSlopeWeight t*radialInverseRedshift h'*k*q'|≤t^2*d
    rw [show radialSlopeWeight t*radialInverseRedshift h*k*q-
      radialSlopeWeight t*radialInverseRedshift h'*k*q'=
        radialSlopeWeight t*(((radialInverseRedshift h-radialInverseRedshift h')*k)*q+
          (radialInverseRedshift h'*k)*(q-q')) by ring,abs_mul,abs_of_nonneg W0]
    have B:|((radialInverseRedshift h-radialInverseRedshift h')*k)*q|≤(4*d*(1/16))*2:=by
      rw [abs_mul,abs_mul,abs_of_nonneg q0]
      exact mul_le_mul (mul_le_mul R K (abs_nonneg _) (by positivity)) q2 q0 (by positivity)
    have C:|(radialInverseRedshift h'*k)*(q-q')|≤(2*(1/16))*((9/16)*d):=by
      rw [abs_mul,abs_mul,abs_of_pos R0']
      exact mul_le_mul (mul_le_mul R1' K (abs_nonneg _) (by norm_num)) Q0 (abs_nonneg _) (by norm_num)
    have J:|((radialInverseRedshift h-radialInverseRedshift h')*k)*q+
        (radialInverseRedshift h'*k)*(q-q')|≤d:=
      (abs_add_le _ _).trans (by linarith only [B,C,d0])
    exact mul_le_mul W1 J (abs_nonneg _) (sq_nonneg _)

#print axioms radial_small_slope_lipschitz
end AdS4CFT3.DiskQES.Covariant
