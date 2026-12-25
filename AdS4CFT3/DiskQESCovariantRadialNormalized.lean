import AdS4CFT3.DiskQESCovariantRadialActualEuler

/-! # Endpoint-regular normalized coupled radial Hamilton system

Both actual axis currents vanish. Removing their common factor
(1−t) produces a nonsingular determinant gap throughout the
closed radial interval. The normalized spatial slope weights
vanish quadratically at the UV rim; no division by the actual
vanishing axis factor remains. These formulas are suitable for
a true radial two-point boundary-value construction. -/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def radialSlopeWeight (t : ℝ):ℝ:=t^2/(1+t)
def radialGapWeight (t : ℝ):ℝ:=t^4*(1-t)/(1+t)
def radialInverseRedshift (h : ℝ):ℝ:=exp (2*h)
def radialNormalizedGap (t h y k : ℝ):ℝ:=
  1-radialGapWeight t*(y^2-radialInverseRedshift h*k^2)
def radialNormalizedSpatial (t h y k : ℝ):ℝ:=
  radialSlopeWeight t*y/sqrt (radialNormalizedGap t h y k)
def radialNormalizedTemporal (t h y k : ℝ):ℝ:=
  radialSlopeWeight t*radialInverseRedshift h*k/sqrt (radialNormalizedGap t h y k)

theorem radial_inverse_redshift (h : ℝ):1/redshift h=radialInverseRedshift h := by
  unfold redshift radialInverseRedshift
  rw [exp_neg,inv_pow,one_div,inv_inv,←Real.exp_natCast_mul]
  norm_num

theorem radial_normalized_weight_bounds {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    0≤radialSlopeWeight t ∧ radialSlopeWeight t≤t^2 ∧
    0≤radialGapWeight t ∧ radialGapWeight t≤1 := by
  have A:0<1+t:=by linarith only [T.1]
  have L:t^2≤1:=by nlinarith only [T.1,T.2,mul_nonneg T.1 (sub_nonneg.mpr T.2)]
  have L4:t^4≤1:=by nlinarith only [L,sq_nonneg t,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr L)]
  constructor
  · unfold radialSlopeWeight;positivity
  constructor
  · unfold radialSlopeWeight
    apply (div_le_iff₀ A).mpr
    nlinarith only [mul_nonneg (sq_nonneg t) T.1]
  constructor
  · unfold radialGapWeight
    exact div_nonneg (mul_nonneg (pow_nonneg T.1 _) (sub_nonneg.mpr T.2)) A.le
  · unfold radialGapWeight
    apply (div_le_iff₀ A).mpr
    have E:t^4*(1-t)≤1*(1-t):=mul_le_mul_of_nonneg_right L4 (sub_nonneg.mpr T.2)
    linarith only [E,T.1]

theorem radial_normalized_gap_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h y k : ℝ):
    radialCovariantInverseGap t h ((1-t)*y) ((1-t)*k)=radialNormalizedGap t h y k := by
  have A:0<1+t:=by linarith only [T.1]
  have B:0<1-t:=by linarith only [T.2]
  have α:0<redshift h:=temporal_redshift_positive h
  unfold radialCovariantInverseGap radialNormalizedGap radialGapWeight
  rw [←radial_inverse_redshift]
  have E:ang t=(1-t)*(1+t):=by unfold ang;ring
  rw [E]
  field_simp [A.ne',B.ne',α.ne']
  <;> ring

theorem radial_normalized_slopes_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h y k : ℝ):
    radialCovariantInverseSpatial t h ((1-t)*y) ((1-t)*k)=radialNormalizedSpatial t h y k ∧
    radialCovariantInverseTemporal t h ((1-t)*y) ((1-t)*k)=radialNormalizedTemporal t h y k := by
  have A:0<1+t:=by linarith only [T.1]
  have B:0<1-t:=by linarith only [T.2]
  have α:0<redshift h:=temporal_redshift_positive h
  unfold radialCovariantInverseSpatial radialCovariantInverseTemporal
  rw [radial_normalized_gap_exact T]
  unfold radialNormalizedSpatial radialNormalizedTemporal radialSlopeWeight
  rw [←radial_inverse_redshift]
  have E:ang t=(1-t)*(1+t):=by unfold ang;ring
  rw [E]
  constructor
  · congr 1
    field_simp [A.ne',B.ne']
  · congr 1
    field_simp [A.ne',B.ne',α.ne']
    <;> ring

theorem radial_normalized_gap_spatial_bound {t h y k : ℝ} (T : t∈Icc (0:ℝ) 1)
    (Y : |y|≤1/2):
    (3/4:ℝ)≤radialNormalizedGap t h y k := by
  obtain ⟨_,_,V0,V1⟩:=radial_normalized_weight_bounds T
  have E:y^2≤(1/2:ℝ)^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) Y 2
  have R:0≤radialInverseRedshift h*k^2:=by unfold radialInverseRedshift;positivity
  have L:radialGapWeight t*(y^2-radialInverseRedshift h*k^2)≤radialGapWeight t*y^2:=
    mul_le_mul_of_nonneg_left (sub_le_self _ R) V0
  have L1:radialGapWeight t*y^2≤1*y^2:=mul_le_mul_of_nonneg_right V1 (sq_nonneg _)
  unfold radialNormalizedGap
  nlinarith only [L,L1,E]

theorem radial_normalized_spacelike_inverse {t h y k : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (Y : |y|≤1/2):
    0<radialCovariantDet t h (radialNormalizedSpatial t h y k) (radialNormalizedTemporal t h y k) ∧
    radialCovariantSpatialCurrent t h (radialNormalizedSpatial t h y k) (radialNormalizedTemporal t h y k)=(1-t)*y ∧
    radialCovariantTemporalCurrent t h (radialNormalizedSpatial t h y k) (radialNormalizedTemporal t h y k)=(1-t)*k := by
  have D:0<radialCovariantInverseGap t h ((1-t)*y) ((1-t)*k):=by
    rw [radial_normalized_gap_exact T]
    exact lt_of_lt_of_le (by norm_num) (radial_normalized_gap_spatial_bound (Ioo_subset_Icc_self T) Y)
  obtain ⟨P,A⟩:=radial_normalized_slopes_exact T h y k
  rw [←P,←A,radial_covariant_inverse_det_exact T h _ _ D]
  exact ⟨div_pos one_pos D,radial_covariant_inverse_currents_exact T h _ _ D⟩

theorem radial_normalized_uv_bounds {t h y k M : ℝ} (T : t∈Icc (0:ℝ) 1)
    (Y : |y|≤1/2) (K : |radialInverseRedshift h*k|≤M):
    |radialNormalizedSpatial t h y k|≤t^2 ∧
    |radialNormalizedTemporal t h y k|≤2*M*t^2 := by
  obtain ⟨W0,W1,_,_⟩:=radial_normalized_weight_bounds T
  have G: (1/2:ℝ)≤sqrt (radialNormalizedGap t h y k):=by
    have E:=radial_normalized_gap_spatial_bound (h:=h) (k:=k) T Y
    calc
      (1/2:ℝ)=sqrt (1/4):=by rw [show (1/4:ℝ)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]
      _≤sqrt (radialNormalizedGap t h y k):=sqrt_le_sqrt (by linarith only [E])
  have G0:0<sqrt (radialNormalizedGap t h y k):=lt_of_lt_of_le (by norm_num) G
  have M0:0≤M:=(abs_nonneg _).trans K
  constructor
  · unfold radialNormalizedSpatial
    rw [abs_div,abs_mul,abs_of_nonneg W0,abs_of_pos G0]
    apply (div_le_iff₀ G0).mpr
    calc
      radialSlopeWeight t*|y|≤t^2*(1/2):=mul_le_mul W1 Y (abs_nonneg _) (sq_nonneg _)
      _≤t^2*sqrt (radialNormalizedGap t h y k):=mul_le_mul_of_nonneg_left G (sq_nonneg _)
  · unfold radialNormalizedTemporal
    rw [abs_div,show radialSlopeWeight t*radialInverseRedshift h*k=radialSlopeWeight t*(radialInverseRedshift h*k) by ring,
      abs_mul,abs_of_nonneg W0,abs_of_pos G0]
    apply (div_le_iff₀ G0).mpr
    calc
      radialSlopeWeight t*|radialInverseRedshift h*k|≤t^2*M:=mul_le_mul W1 K (abs_nonneg _) (sq_nonneg _)
      _=2*M*t^2*(1/2):=by ring
      _≤2*M*t^2*sqrt (radialNormalizedGap t h y k):=mul_le_mul_of_nonneg_left G (by positivity)

#print axioms radial_normalized_spacelike_inverse
#print axioms radial_normalized_uv_bounds
end AdS4CFT3.DiskQES.Covariant
