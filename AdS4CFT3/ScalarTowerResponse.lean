import AdS4CFT3.ScalarMassTower

/-! Cutoff momenta after subtracting the canonical contribution of the local
counterterm polynomial, first algebraically at finite z, then z→0. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter Polynomial
open scoped Topology
noncomputable section

def localCounterField (s : ℝ) (n : ℕ) (ξ : E3) (z : ℝ) :=
  z^(3-(3/2+(s+n)))*(counterPolynomial s n).eval (physicalFrequencySq ξ*z^2)

def renormalizedModeMomentum (s : ℝ) (n : ℕ) (ξ : E3) (z : ℝ) :=
    subtractedRadialResponse (3/2+(s+n)) (sourcedField (3/2+(s+n)) (cosineSource ξ) 0) z -
    subtractedRadialResponse (3/2+(s+n)) (localCounterField s n ξ) z

private theorem lift_euler {d w z v' : ℝ} {v : ℝ→ℝ} (hz : 0<z) (hv : HasDerivAt v v' (w*z^2)) :
    subtractedRadialResponse d (fun t : ℝ => t^(3-d)*v (w*t^2)) z =
      (2*w)*z^(5-2*d)*v' := by
  have hb : HasDerivAt (fun t : ℝ => w*t^2) (w*(2*z)) z := by
    apply ((hasDerivAt_pow 2 z).const_mul w).congr_deriv;norm_num
  have hder := (hasDerivAt_rpow_const (p:=3-d) (Or.inl hz.ne')).mul (hv.comp z hb)
  rw [subtractedRadialResponse,show deriv (fun t : ℝ => t^(3-d)*v (w*t^2)) z =
    (3-d)*z^(3-d-1)*v (w*z^2)+z^(3-d)*(v'*(w*(2*z))) from hder.deriv,rpow_sub hz (3-d) 1,rpow_one]
  have hscale : z^2*z^(3-d)/z^d=z^(5-2*d) := by
    rw [←rpow_natCast z 2,←rpow_add hz,←Real.rpow_sub hz];push_cast;congr 1;ring
  rw [←hscale];have hp: z^d ≠ 0 := (rpow_pos_of_pos hz d).ne';field_simp;ring

private theorem positive_field_eq {a z : ℝ} (ha : 0<a) (hz : 0<z) (ξ : E3) :
    sourcedField (3/2+a) (cosineSource ξ) 0 z =
      z^(3-(3/2+a))*modeProfile a (physicalFrequencySq ξ*z^2) := by
  rw [←finite_mode_profile ha hz ξ,←mul_assoc,←rpow_add hz,show 3-(3/2+a)+(3/2+a-3)=0 by ring,rpow_zero,one_mul]

/-- One finite-cutoff formula shared by noninteger and integer masses.
For a=s+n, the renormalized canonical momentum in the next strip η=a+1 is
−2w^(a+1)/a times the normalized **field** remainder in the previous strip. -/
theorem raised_momentum_identity {s z : ℝ} (hs : 0<s) (hz : 0<z) (n : ℕ) {ξ : E3} (hξ : ξ≠0) :
    renormalizedModeMomentum s (n+1) ξ z =
      (-2*(physicalFrequencySq ξ)^(s+n+1)/(s+n))*
        ((modeProfile (s+n) (physicalFrequencySq ξ*z^2)-(counterPolynomial s n).eval (physicalFrequencySq ξ*z^2))/(physicalFrequencySq ξ*z^2)^(s+n)) := by
  let a := s+n; let w := physicalFrequencySq ξ;let d:=3/2+(a+1)
  have ha : 0<a := by dsimp[a];positivity
  have hw : 0<w := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have hcast : s+(n+1:ℕ)=a+1 := by dsimp[a];push_cast;ring
  have he : sourcedField d (cosineSource ξ) 0 =ᶠ[𝓝 z] fun t : ℝ => t^(3-d)*modeProfile (a+1) (w*t^2) :=
    (lt_mem_nhds hz).mono (fun t ht => positive_field_eq (by linarith : 0<a+1) ht ξ)
  have hraw : subtractedRadialResponse d (sourcedField d (cosineSource ξ) 0) z=
      (2*w)*z^(5-2*d)*(-modeProfile a (w*z^2)/a) := by
    calc
      _ = subtractedRadialResponse d (fun t : ℝ => t^(3-d)*modeProfile (a+1) (w*t^2)) z := by unfold subtractedRadialResponse;rw [he.deriv_eq,he.self_of_nhds]
      _ = _ := lift_euler hz (modeProfile_succ_derivative ha (mul_pos hw (sq_pos_of_pos hz)))
  have hct : subtractedRadialResponse d (localCounterField s (n+1) ξ) z=
      (2*w)*z^(5-2*d)*(-(counterPolynomial s n).eval (w*z^2)/a) := by
    unfold localCounterField;rw [hcast]
    change subtractedRadialResponse d (fun t : ℝ => t^(3-d)*(counterPolynomial s (n+1)).eval (w*t^2)) z = _
    apply lift_euler (d:=d) (w:=w) (v:=fun r : ℝ => (counterPolynomial s (n+1)).eval r) hz
    apply ((counterPolynomial s (n+1)).hasDerivAt (w*z^2)).congr_deriv
    rw [counterPolynomial_derivative,eval_mul,eval_neg,eval_C];dsimp[a];ring
  unfold renormalizedModeMomentum;rw [hcast,hraw,hct,show 5-2*d=-(2*a) by dsimp[d];ring,rpow_neg hz.le]
  change _=(-2*w^(a+1)/a)*((modeProfile a (w*z^2)-(counterPolynomial s n).eval (w*z^2))/(w*z^2)^a)
  rw [rpow_add hw,rpow_one,Real.mul_rpow hw.le (sq_nonneg _),←rpow_natCast z 2,←rpow_mul hz.le];push_cast
  field_simp [ha.ne',(rpow_pos_of_pos hw a).ne',(rpow_pos_of_pos hz (2*a)).ne'];ring

/-- True radial-momentum Gamma coefficient in every noninteger strip;
the n=0 case is the existing supercritical plane-wave theorem. -/
theorem canonical_mass_tower {s : ℝ} (hs : 0<s) (hs' : s<1) (n : ℕ) {ξ : E3} (hξ : ξ≠0) :
    Tendsto (renormalizedModeMomentum s n ξ) (𝓝[>] 0)
      (𝓝 (2*(s+n)*(Gamma (-(s+n))/Gamma (s+n))*(physicalFrequencySq ξ)^(s+n))) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    have he (z : ℝ) (hz : 0<z) : subtractedRadialResponse (3/2+s) (localCounterField s 0 ξ) z=0 := by
      have hct : localCounterField s 0 ξ=fun t:ℝ => t^(3-(3/2+s))*(fun _ : ℝ => (1:ℝ)) (physicalFrequencySq ξ*t^2) := by funext t;simp [localCounterField,counterPolynomial]
      rw [hct,lift_euler hz (hasDerivAt_const (physicalFrequencySq ξ*z^2) (1:ℝ)),mul_zero]
    have hc := canonical_cosine_spectral hs hs' ξ 0
    have hΓ : spectralResponse s ξ = (Gamma (-s)/Gamma s)*(physicalFrequencySq ξ)^s := by
      unfold spectralResponse physicalFrequencySq;rw [show 1-s= -s+1 by ring,Gamma_add_one (neg_ne_zero.mpr hs.ne')];field_simp [hs.ne']
    rw [show cosineSource ξ 0=1 by simp[cosineSource],mul_one,hΓ,←mul_assoc] at hc
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold renormalizedModeMomentum;rw [Nat.cast_zero,add_zero,he z hz,sub_zero]
  | succ n =>
    let a:=s+n;let w:=physicalFrequencySq ξ
    have ha : 0<a := by dsimp[a];positivity
    have ha1 : 0<a+1 := by linarith
    have hw : 0<w := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
    have hcast : s+(n+1:ℕ)=a+1 := by dsimp[a];push_cast;ring
    have harg : Tendsto (fun z : ℝ => w*z^2) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr;constructor
      · have H : Continuous (fun z:ℝ => w*z^2) := by fun_prop
        simpa using H.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with z hz using mul_pos hw (sq_pos_of_pos (show 0<z from hz))
    have H := ((profile_counterterm_tower hs hs' n).comp harg).const_mul (-2*w^(a+1)/a)
    have hc : (-2*w^(a+1)/a)*(Gamma (-a)/Gamma a)=2*(a+1)*(Gamma (-(a+1))/Gamma (a+1))*w^(a+1) := by
      rw [Gamma_add_one ha.ne',show -a= -(a+1)+1 by ring,Gamma_add_one (neg_ne_zero.mpr ha1.ne')];field_simp[ha.ne',(Gamma_pos_of_pos ha).ne']
    rw [hcast,←hc]
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz using (raised_momentum_identity hs hz n hξ).symm

#print axioms canonical_mass_tower
end
end AdS4CFT3.Scalar
