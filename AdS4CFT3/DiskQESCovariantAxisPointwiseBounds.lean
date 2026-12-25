import AdS4CFT3.DiskQESCovariantRegularTwoNormalTraces

/-! # True axial estimates of the nonlinear covariant normal momenta

Finite-energy regular angular slopes vanish at the axis,
so their actual linear bound removes the angular metric pole.
With one bound m on the radial and angular-linear jets and
redshift, the full mixed-minor temporal quadratic is O(1−t),
the spacelike determinant approaches one uniformly, and both
actual radial normal conjugate momenta vanish at least
linearly. This is the genuine coupled nonlinear axial end,
not a static background assertion.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

theorem covariant_axis_angular_weighted_bound {t m q : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (m0 : 0≤m) (Q : |q|≤m*(1-t)):
    q^2/ang t≤m^2*(1-t) := by
  have A:0<ang t:=ang_pos T
  have Q0:q^2≤m^2*(1-t)^2:=by
    simpa only [sq_abs,mul_pow] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg m0 (sub_nonneg.mpr T.2.le))).mpr Q
  apply (div_le_iff₀ A).mpr
  apply Q0.trans
  have B:(1-t)^2≤(1-t)*ang t:=by
    unfold ang
    nlinarith only [mul_nonneg T.1.le (sq_nonneg (1-t))]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left B (sq_nonneg m)

theorem covariant_axis_K_bound {t m p q : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (m0 : 0≤m) (P : |p|≤m) (Q : |q|≤m*(1-t)):
    K t p q≤3*m^2*(1-t) := by
  have P0:p^2≤m^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p) m0).mpr P
  have A:ang t≤2*(1-t):=by unfold ang;nlinarith only [sq_nonneg (1-t)]
  have E:ang t*p^2≤(2*(1-t))*m^2:=mul_le_mul A P0 (sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr T.2.le))
  have Q0:=covariant_axis_angular_weighted_bound T m0 Q
  unfold K
  nlinarith only [E,Q0]

theorem covariant_axis_minor_bound {t m p q a b : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (m0 : 0≤m) (P : |p|≤m) (Q : |q|≤m*(1-t)) (A : |a|≤m) (B : |b|≤m*(1-t)):
    |minor p q a b|≤2*m^2*(1-t) := by
  unfold minor
  have E:|p*b-q*a|≤|p*b|+|q*a|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (p*b) (-(q*a))
  rw [abs_mul,abs_mul] at E
  have K:=mul_le_mul P B (abs_nonneg _) m0
  have L:=mul_le_mul Q A (abs_nonneg _) (mul_nonneg m0 (sub_nonneg.mpr T.2.le))
  nlinarith only [E,K,L]

theorem covariant_axis_temporal_quadratic_bound {t m p q a b : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (m0 : 0≤m) (P : |p|≤m) (Q : |q|≤m*(1-t)) (A : |a|≤m) (B : |b|≤m*(1-t)):
    temporalQuadratic t p q a b≤(3*m^2+4*m^4)*(1-t) := by
  have K0:=covariant_axis_K_bound T m0 A B
  have J:=covariant_axis_minor_bound T m0 P Q A B
  have J0:(minor p q a b)^2≤(2*m^2*(1-t))^2:=by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg m))
      (sub_nonneg.mpr T.2.le))).mpr J
  have E:(1-t)^2≤1-t:=by nlinarith only [mul_nonneg T.1.le (sub_nonneg.mpr T.2.le)]
  have J1:(minor p q a b)^2≤4*m^4*(1-t):=J0.trans (by
    have L:=mul_le_mul_of_nonneg_left E (show (0:ℝ)≤4*m^4 by positivity)
    nlinarith only [L])
  unfold temporalQuadratic
  nlinarith only [K0,J1]

theorem covariant_axis_determinant_lower {t h m p q a b : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (m0 : 0≤m) (H : redshift h≤m) (P : |p|≤m) (Q : |q|≤m*(1-t)) (A : |a|≤m) (B : |b|≤m*(1-t)):
    1-m*(3*m^2+4*m^4)*(1-t)≤determinant t h p q a b := by
  have K0:=K_nonneg T p q
  have E:=covariant_axis_temporal_quadratic_bound T m0 P Q A B
  have F:=mul_le_mul H E (temporal_quadratic_nonneg T _ _ _ _) m0
  rw [temporal_determinant_exact]
  nlinarith only [F,K0]

theorem covariant_axis_radial_momenta_bound {t h m p q a b : ℝ} (T : t∈Ioo (1/2:ℝ) 1)
    (m0 : 0≤m) (H : redshift h≤m) (P : |p|≤m) (Q : |q|≤m*(1-t)) (A : |a|≤m) (B : |b|≤m*(1-t))
    (D : (1/2:ℝ)≤determinant t h p q a b):
    |spatialConjugateMomentumR t h p q a b/t^2|≤8*(2*m+2*m^4)*(1-t) ∧
    |redshift h*temporalMatrixRadial t p q a b/(t^2*sqrt (determinant t h p q a b))|≤8*m*(2*m+2*m^3)*(1-t) := by
  have T0:t∈Ioo (0:ℝ) 1:=⟨by linarith only [T.1],T.2⟩
  have G:0≤1-t:=sub_nonneg.mpr T.2.le
  have D0:0≤determinant t h p q a b:=(by norm_num : (0:ℝ)≤1/2).trans D
  have J0:=covariant_axis_minor_bound T0 m0 P Q A B
  have L:ang t≤2*(1-t):=by unfold ang;nlinarith only [sq_nonneg (1-t)]
  have A0:(1/2:ℝ)≤sqrt (determinant t h p q a b):=by
    apply (le_sqrt (by norm_num) D0).mpr
    linarith only [D]
  have t0:(1/4:ℝ)≤t^2:=by nlinarith only [T.1,sq_nonneg (t-1/2)]
  have N:(1/8:ℝ)≤t^2*sqrt (determinant t h p q a b):=by
    nlinarith only [mul_le_mul t0 A0 (by norm_num : (0:ℝ)≤1/2) (sq_nonneg t)] 
  have N0:0<t^2*sqrt (determinant t h p q a b):=(by norm_num : (0:ℝ)<1/8).trans_le N
  have E:ang t*|p|≤2*(1-t)*m:=mul_le_mul L P (abs_nonneg _) (mul_nonneg (by norm_num) G)
  have F:ang t*|a|≤2*(1-t)*m:=mul_le_mul L A (abs_nonneg _) (mul_nonneg (by norm_num) G)
  have B0:|b|≤m:=B.trans (by nlinarith only [mul_nonneg m0 T0.1.le])
  have Q0:|q|≤m:=Q.trans (by nlinarith only [mul_nonneg m0 T0.1.le])
  have G0:0≤redshift h:=(temporal_redshift_positive h).le
  have E0: redshift h*|b| *|minor p q a b|≤m*m*(2*m^2*(1-t)):=
    mul_le_mul (mul_le_mul H B0 (abs_nonneg _) m0) J0 (abs_nonneg _) (mul_nonneg m0 m0)
  have F0:|q| *|minor p q a b|≤m*(2*m^2*(1-t)):=mul_le_mul Q0 J0 (abs_nonneg _) m0
  constructor
  · have W:|ang t*p-redshift h*b*minor p q a b|≤(2*m+2*m^4)*(1-t):=by
      have Z:|ang t*p-redshift h*b*minor p q a b|≤|ang t*p|+|redshift h*b*minor p q a b|:=by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (ang t*p) (-(redshift h*b*minor p q a b))
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (ang_pos T0).le,abs_of_nonneg G0] at Z
      nlinarith only [Z,E,E0]
    have W0:0≤(2*m+2*m^4)*(1-t):=mul_nonneg (by positivity) G
    unfold spatialConjugateMomentumR
    rw [div_div, mul_comm (sqrt _) (t^2),abs_div,abs_of_nonneg N0.le]
    apply (div_le_iff₀ N0).mpr
    have J:=mul_le_mul_of_nonneg_left N (show 0≤8*((2*m+2*m^4)*(1-t)) by positivity)
    nlinarith only [W,J]
  · have W:|temporalMatrixRadial t p q a b|≤(2*m+2*m^3)*(1-t):=by
      have Z:temporalMatrixRadial t p q a b=ang t*a-q*minor p q a b:=by
        unfold temporalMatrixRadial temporal11 temporal12 minor;ring
      rw [Z]
      have J:|ang t*a-q*minor p q a b|≤|ang t*a|+|q*minor p q a b|:=by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (ang t*a) (-(q*minor p q a b))
      rw [abs_mul,abs_mul,abs_of_nonneg (ang_pos T0).le] at J
      nlinarith only [J,F,F0]
    have L0:0≤(2*m+2*m^3)*(1-t):=mul_nonneg (by positivity) G
    have W1:=mul_le_mul H W (abs_nonneg _) m0
    rw [abs_div,abs_mul,abs_of_nonneg G0,abs_of_nonneg N0.le]
    apply (div_le_iff₀ N0).mpr
    have J:=mul_le_mul_of_nonneg_left N (show 0≤8*m*((2*m+2*m^3)*(1-t)) by positivity)
    nlinarith only [W1,J]

#print axioms covariant_axis_determinant_lower
#print axioms covariant_axis_radial_momenta_bound
end AdS4CFT3.DiskQES.Covariant
