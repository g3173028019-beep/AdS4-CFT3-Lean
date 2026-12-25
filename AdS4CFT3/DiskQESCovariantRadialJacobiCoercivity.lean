import AdS4CFT3.DiskQESCovariantRadialScaledJacobi

/-! # Sign-flipped actual coupled Jacobi coercivity

The original two-normal Hessian is indefinite, as required
for a Lorentzian saddle. Its real spatial block obeys the
verified height-minus-gradient estimate; the genuine temporal
loss block is uniformly positive when sign reversed. At
a diagonal test with the time normal reversed, *all* mixed
second variations cancel by exact symmetry, giving a coercive
weighted-gradient estimate modulo the physical height term.
This is the correct elliptic weak response estimate, not a
positive claim for the unflipped Lorentzian Hessian.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_scaled_spatial_block_lower {t h p a : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (H : |h|≤1/16) (P : |p|≤t^2/8) (A : |a|≤t^2/4) (x : ScaledNormalJet):
    (1/2)*((x 1)^2+(x 2)^2)-(1/4)*(x 0)^2≤
      radialScaledHessianPair t h p a (scaledSpatialJet x) (scaledSpatialJet x) := by
  have E:=radial_small_spatial_second_variation_lower T H P A (x 0)
    (scaledPhysicalRadial t (x 1)) (scaledPhysicalAngular t (x 2))
  obtain ⟨R,Q⟩:=scaled_physical_weights_exact T (x 1) (x 2)
  rw [R,Q] at E
  have F:=radial_scaled_hessian_exact T h p a (scaledSpatialJet x)
  have R0:scaledSpatialJet x 0=x 0:=by rfl
  have R1:scaledSpatialJet x 1=x 1:=by rfl
  have R2:scaledSpatialJet x 2=x 2:=by rfl
  have R3:scaledSpatialJet x 3=0:=by rfl
  have R4:scaledSpatialJet x 4=0:=by rfl
  rw [R0,R1,R2,R3,R4] at F
  simp only [scaledPhysicalRadial,scaledPhysicalAngular,mul_zero,zero_div] at F
  change covariantNormalSecondVariationDensity t h p 0 a 0 (x 0)
    (scaledPhysicalRadial t (x 1)) (scaledPhysicalAngular t (x 2)) 0 0=
      radialScaledHessianPair t h p a (scaledSpatialJet x) (scaledSpatialJet x) at F
  simpa only [F] using E

theorem radial_small_redshift_lower {h : ℝ} (H : |h|≤1/16):
    (1/2:ℝ)≤redshift h := by
  have E: (15/16:ℝ)≤exp (-h):=by
    linarith only [Real.add_one_le_exp (-h),(abs_le.mp H).2]
  have L:=pow_le_pow_left₀ (by norm_num : 0≤(15/16:ℝ)) E 2
  unfold redshift
  linarith only [L]

theorem radial_scaled_temporal_block_negative_lower {t h p a : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (H : |h|≤1/16) (P : |p|≤t^2/8) (A : |a|≤t^2/4) (x : ScaledNormalJet):
    (1/3)*((x 3)^2+(x 4)^2)≤
      -radialScaledHessianPair t h p a (scaledTemporalJet x) (scaledTemporalJet x) := by
  let d:=radialCovariantDet t h p a
  obtain ⟨D0,D1,_,_,_,_⟩:=radial_small_jet_determinant_bounds T H P A
  have d0:(7/8:ℝ)≤d:=D0
  have d1:d≤65/64:=D1
  have dp:0<d:=lt_of_lt_of_le (by norm_num) d0
  have W:0<sqrt d:=sqrt_pos.mpr dp
  have W1:sqrt d≤9/8:=by
    rw [←sqrt_sq (by norm_num : 0≤(9/8:ℝ))]
    exact sqrt_le_sqrt (by linarith only [d1])
  have α:0<redshift h:=temporal_redshift_positive h
  have α0:(1/2:ℝ)≤redshift h:=radial_small_redshift_lower H
  have LB:(1/3:ℝ)≤redshift h/sqrt d:=(le_div_iff₀ W).mpr (by linarith only [W1,α0])
  have K0:0≤(x 3)^2+(x 4)^2:=by positivity
  have K1:0≤ang t*(p*x 4)^2:=mul_nonneg (ang_pos T).le (sq_nonneg _)
  have E:-radialScaledHessianPair t h p a (scaledTemporalJet x) (scaledTemporalJet x)=
      redshift h/sqrt d*((x 3)^2+(x 4)^2+ang t*(p*x 4)^2)+
      (redshift h*sqrt (ang t)*a*x 3)^2/(sqrt d)^3:=by
    unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst scaledTemporalJet
    norm_num
    change -((-(d*(redshift h*(x 3*x 3+x 4*x 4+ang t*(p*x 4)*(p*x 4))))-
      (redshift h*sqrt (ang t)*a*x 3)*(redshift h*sqrt (ang t)*a*x 3))/(sqrt d)^3)=_
    field_simp [W.ne']
    rw [sq_sqrt dp.le]
    ring
  rw [E]
  calc
    _≤redshift h/sqrt d*((x 3)^2+(x 4)^2):=mul_le_mul_of_nonneg_right LB K0
    _≤redshift h/sqrt d*((x 3)^2+(x 4)^2+ang t*(p*x 4)^2):=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right K1) (div_nonneg α.le W.le)
    _≤_:=le_add_of_nonneg_right (by positivity)

theorem radial_scaled_signed_hessian_lower {t h p a : ℝ} (T:t∈Ioo (0:ℝ) 1)
    (H : |h|≤1/16) (P : |p|≤t^2/8) (A : |a|≤t^2/4) (x : ScaledNormalJet):
    (1/2)*((x 1)^2+(x 2)^2)+(1/3)*((x 3)^2+(x 4)^2)-(1/4)*(x 0)^2≤
      radialScaledHessianPair t h p a x (scaledTimeFlip x) := by
  have S:=radial_scaled_spatial_block_lower T H P A x
  have U:=radial_scaled_temporal_block_negative_lower T H P A x
  rw [radial_scaled_time_flip_diagonal]
  linarith only [S,U]

#print axioms radial_scaled_signed_hessian_lower
end AdS4CFT3.DiskQES.Covariant
