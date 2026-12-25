import AdS4CFT3.DiskQESCovariantRadialSmallSlopes
import AdS4CFT3.DiskQESCovariantNormalHessian

/-! # Genuine spatial second variation at a small radial Lorentzian jet

Height curvature alone can be negative. At the actual small radial
stationary solution, however, the time slope is O(t²), and its
negative height and mixed contributions admit a quantitative
physical bound. The full spatial second variation density is at
least 1/2 of the true weighted gradient square minus 1/4 of
the height square. The latter can then be controlled by the
actual physical radial Hardy bound, without assuming joint
height convexity. -/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_small_redshift_bound {h : ℝ} (H : |h|≤1/16):0<redshift h ∧ redshift h≤2 := by
  have E:redshift h=radialInverseRedshift (-h):=by
    unfold redshift radialInverseRedshift
    rw [pow_two,←exp_add];congr 1;ring
  rw [E]
  exact radial_inverse_redshift_small (by simpa only [abs_neg] using H)

theorem radial_spatial_hessian_numerators (t h p a k r s : ℝ) (V:ang t≠0):
    covariantDetFirstHalf t h p 0 a 0 k r s 0 0=
      ang t*p*r+redshift h*ang t*a^2*k ∧
    covariantDetSecondHalf t h p 0 a 0 k r s 0 0=
      ang t*r^2+(1-redshift h*ang t*a^2)*s^2/ang t-2*redshift h*ang t*a^2*k^2 := by
  constructor
  · unfold covariantDetFirstHalf temporalQuadratic normalTemporalMixFirst normalMinorFirst K minor
    ring
  · unfold covariantDetSecondHalf temporalQuadratic normalTemporalMixFirst normalTemporalMixSecondHalf
      normalMinorFirst normalMinorSecondHalf K minor
    field_simp [V]
    <;> ring

theorem radial_small_jet_determinant_bounds {t h p a : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (H : |h|≤1/16) (P : |p|≤t^2/8) (A : |a|≤t^2/4):
    (7/8:ℝ)≤determinant t h p 0 a 0 ∧ determinant t h p 0 a 0≤65/64 ∧
    0≤redshift h*ang t*a^2 ∧ redshift h*ang t*a^2≤1/8 ∧
    redshift h*ang t*a^2≤t^2/32 ∧ ang t*p^2≤1/64 := by
  have V0:0<ang t:=ang_pos T
  have V1:ang t≤1:=by unfold ang;linarith only [sq_nonneg t]
  have T2:t^2≤1:=by simpa using pow_le_pow_left₀ T.1.le T.2.le 2
  have T4:t^4≤1:=by simpa using pow_le_pow_left₀ T.1.le T.2.le 4
  have V2:ang t*t^2≤1/4:=by unfold ang;nlinarith only [sq_nonneg (t^2-1/2)]
  have V3:ang t*t^4≤t^2/4:=by
    nlinarith only [mul_le_mul_of_nonneg_right V2 (sq_nonneg t)]
  obtain ⟨R0,R1⟩:=radial_small_redshift_bound H
  have PB:p^2≤(t^2/8)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) P 2
  have AB:a^2≤(t^2/4)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) A 2
  have PB0:ang t*p^2≤1/64:=by
    have E:=mul_le_mul V1 PB (sq_nonneg p) zero_le_one
    nlinarith only [E,T4]
  have AB0:redshift h*ang t*a^2≤t^2/32:=by
    have E:=mul_le_mul R1 (mul_le_mul_of_nonneg_left AB V0.le) (mul_nonneg V0.le (sq_nonneg a)) (by norm_num : 0≤(2:ℝ))
    nlinarith only [E,V3]
  have AB1:redshift h*ang t*a^2≤1/8:=by linarith only [AB0,T2]
  have Q0:0≤redshift h*ang t*a^2:=by positivity
  have D:determinant t h p 0 a 0=1+ang t*p^2-redshift h*ang t*a^2:=radial_covariant_det_formula t h p a
  exact ⟨by nlinarith only [D,AB1,mul_nonneg V0.le (sq_nonneg p)],
    by linarith only [D,PB0,Q0],Q0,AB1,AB0,PB0⟩

theorem radial_small_spatial_second_variation_lower {t h p a : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (H : |h|≤1/16) (P : |p|≤t^2/8) (A : |a|≤t^2/4) (k r s : ℝ):
    (1/2)*(radialWeight t*r^2+angularWeight t*s^2)-(1/4)*k^2≤
      covariantNormalSecondVariationDensity t h p 0 a 0 k r s 0 0 := by
  let d:=determinant t h p 0 a 0
  let c:=redshift h*ang t*a^2
  obtain ⟨D0,D1,C0,C1,C2,P0⟩:=radial_small_jet_determinant_bounds T H P A
  have D0':(7/8:ℝ)≤d:=D0
  have D1':d≤65/64:=D1
  have C0':0≤c:=C0
  have C1':c≤1/8:=C1
  have C2':c≤t^2/32:=C2
  have dp:0<d:=lt_of_lt_of_le (by norm_num) D0'
  have V0:0<ang t:=ang_pos T
  have U0:0≤ang t*r^2:=by positivity
  have Z0:0≤s^2/ang t:=by positivity
  have S0:0≤t^2*k^2:=by positivity
  have M:(ang t*p*r+c*k)^2≤2*(ang t*p*r)^2+2*(c*k)^2:=by
    nlinarith only [sq_nonneg (ang t*p*r-c*k)]
  have P1: (ang t*p*r)^2≤(1/64)*(ang t*r^2):=by
    nlinarith only [mul_le_mul_of_nonneg_right P0 U0]
  have C3:2*d*c≤(65/1024)*t^2:=by
    have E:=mul_le_mul D1' C2' C0' (by norm_num : 0≤(65/64:ℝ))
    linarith only [E]
  have C4:2*c^2≤(1/128)*t^2:=by
    have E:=mul_le_mul C1' C2' C0' (by norm_num : 0≤(1/8:ℝ))
    linarith only [E]
  have C5:d*(1-c)≥3/4:=by
    have E:=mul_le_mul D0' (show (7/8:ℝ)≤1-c by linarith only [C1']) (by norm_num) dp.le
    linarith only [E]
  obtain ⟨N1,N2⟩:=radial_spatial_hessian_numerators t h p a k r s V0.ne'
  unfold covariantNormalSecondVariationDensity
  rw [N1,N2,show 2*redshift h*ang t*a^2*k^2=2*c*k^2 by unfold c;ring]
  change (1/2)*(radialWeight t*r^2+angularWeight t*s^2)-(1/4)*k^2≤
    (d*(ang t*r^2+(1-c)*s^2/ang t-2*c*k^2)-(ang t*p*r+c*k)^2)/(t^2*(sqrt d)^3)
  have L: (3/4)*(ang t*r^2+s^2/ang t)-(1/8)*t^2*k^2≤
      d*(ang t*r^2+(1-c)*s^2/ang t-2*c*k^2)-(ang t*p*r+c*k)^2:=by
    have E:=mul_le_mul_of_nonneg_right D0' U0
    have E1:=mul_le_mul_of_nonneg_right C5 Z0
    have E2:=mul_le_mul_of_nonneg_right C3 (sq_nonneg k)
    have E3:=mul_le_mul_of_nonneg_right C4 (sq_nonneg k)
    have P2:2*(ang t*p*r)^2≤(1/32)*(ang t*r^2):=by linarith only [P1]
    calc
      _≤(7/8)*(ang t*r^2)+(3/4)*(s^2/ang t)-(65/1024)*(t^2*k^2)-
          (1/32)*(ang t*r^2)-(1/128)*(t^2*k^2):=by linarith only [U0,S0]
      _≤d*(ang t*r^2)+d*(1-c)*(s^2/ang t)-(2*d*c)*k^2-
          2*(ang t*p*r)^2-(2*c^2)*k^2:=by linarith only [E,E1,E2,E3,P2]
      _≤_:=by
        rw [show (2*c^2)*k^2=2*(c*k)^2 by ring,
          show d*(ang t*r^2+(1-c)*s^2/ang t-2*c*k^2)=
            d*(ang t*r^2)+d*(1-c)*(s^2/ang t)-(2*d*c)*k^2 by ring]
        linarith only [M]
  have Q0:(4/5:ℝ)≤sqrt d:=by
    rw [←sqrt_sq (by norm_num : 0≤(4/5:ℝ))]
    exact sqrt_le_sqrt (by linarith only [D0'])
  have Q1:sqrt d≤9/8:=by
    rw [←sqrt_sq (by norm_num : 0≤(9/8:ℝ))]
    exact sqrt_le_sqrt (by linarith only [D1'])
  have Q2:(1/2:ℝ)≤(sqrt d)^3:=by
    have E:=pow_le_pow_left₀ (by norm_num : 0≤(4/5:ℝ)) Q0 3
    norm_num at E
    linarith only [E]
  have Q3:(sqrt d)^3≤3/2:=by
    have E:=pow_le_pow_left₀ (sqrt_nonneg d) Q1 3
    norm_num at E
    linarith only [E]
  have Den:0<t^2*(sqrt d)^3:=mul_pos (sq_pos_of_pos T.1) (pow_pos (sqrt_pos.mpr dp) _)
  apply (le_div_iff₀ Den).mpr
  apply le_trans ?_ L
  have E:radialWeight t*r^2+angularWeight t*s^2=(ang t*r^2+s^2/ang t)/t^2:=by
    unfold radialWeight angularWeight
    field_simp [T.1.ne',V0.ne']
    <;> ring
  rw [E]
  have Q4:0≤ang t*r^2+s^2/ang t:=add_nonneg U0 Z0
  have Q5:=mul_le_mul_of_nonneg_right Q3 Q4
  have Q6:=mul_le_mul_of_nonneg_right Q2 S0
  have E0:((1/2)*((ang t*r^2+s^2/ang t)/t^2)-(1/4)*k^2)*(t^2*(sqrt d)^3)=
      (1/2)*(sqrt d)^3*(ang t*r^2+s^2/ang t)-(1/4)*(sqrt d)^3*(t^2*k^2):=by
    field_simp [T.1.ne']
    <;> ring
  rw [E0]
  linarith only [Q5,Q6]

#print axioms radial_small_spatial_second_variation_lower
end AdS4CFT3.DiskQES.Covariant
