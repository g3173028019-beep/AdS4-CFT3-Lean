import AdS4CFT3.TwistedIndependentState
/-! # Uniform one-sided radial forces on the physical asymmetric strip
The denominator of the upper radial force is bounded below by b−sin(q);
the denominator of its lower counterpart by a+sin(q), uniformly in the
unbounded real coordinate s. The identity behind this estimate is exact,
including a nonnegative (cosh(s)−1) remainder. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Set Chamber Chamber.Homotopy
theorem a_le (p:Region):a p≤1:=Real.cos_le_one _
theorem b_le (p:Region):b p≤1:=Real.cos_le_one _
theorem radFormula {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):
    radK p s q=Real.log ‖pole (-a p) (sa s q)‖-Real.log ‖pole (b p) (sa s q)‖:=by
  obtain ⟨u,d⟩:=pole_regular h s
  rw [radK,logChi,Complex.sub_re,Complex.log_re,norm_neg,chi,norm_div,Real.log_div (norm_ne_zero_iff.mpr u) (norm_ne_zero_iff.mpr d)]
  simp [Homotopy.center,Complex.mul_re] <;>ring
theorem poleNormSq (c s q:ℝ):‖pole c (sa s q)‖^2=(Real.sinh s*Real.cos q)^2+(c-Real.cosh s*Real.sin q)^2:=by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,pole_re,pole_im];ring
theorem poleGap (c s q:ℝ)(hc:|c|≤1):|c-Real.sin q|≤‖pole c (sa s q)‖:=by
  have id:‖pole c (sa s q)‖^2-(c-Real.sin q)^2=(Real.cosh s-1)*(Real.cosh s+1-2*c*Real.sin q):=by
    rw [poleNormSq];linear_combination (Real.sinh s)^2*(Real.sin_sq_add_cos_sq q)+((Real.sin q)^2-1)*(Real.cosh_sq_sub_sinh_sq s)
  have cm:c*Real.sin q≤1:=by calc
    c*Real.sin q≤|c*Real.sin q|:=le_abs_self _
    _=|c| * |Real.sin q|:=abs_mul _ _
    _≤1*1:=mul_le_mul hc (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) (abs_nonneg _) zero_le_one
    _=1:=one_mul _
  have Z:=Real.one_le_cosh s
  have R:=mul_nonneg (sub_nonneg.mpr Z) (show 0≤Real.cosh s+1-2*c*Real.sin q by linarith)
  nlinarith [sq_abs (c-Real.sin q),abs_nonneg (c-Real.sin q),norm_nonneg (pole c (sa s q))]
theorem normDiff (c d:ℝ)(z:ℂ):|‖pole c z‖-‖pole d z‖|≤|c-d|:=by
  have e:pole c z-pole d z=((c-d:ℝ):ℂ)*I:=by unfold pole;push_cast;ring
  calc
    _≤‖pole c z-pole d z‖:=abs_norm_sub_norm_le _ _
    _=_:=by rw [e,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
theorem shiftGap (p:Region)(z:ℂ):|‖pole (-a p) z‖-‖pole (b p) z‖|≤a p+b p:=by
  have e:=normDiff (-a p) (b p) z;have P:=sumpos p;rw [abs_of_nonpos (by linarith :-a p-b p≤0)] at e;linarith
private theorem logCap {u v L C:ℝ}(pu:0<u)(pv:0<v)(pL:0<L)(pC:0≤C)(h:L≤v)(g:u-v≤C):
    Real.log u-Real.log v≤Real.log (1+C/L):=by
  rw [←Real.log_div pu.ne' pv.ne'];apply Real.log_le_log (div_pos pu pv)
  calc
    u/v≤(v+C)/v:=div_le_div_of_nonneg_right (by linarith) pv.le
    _=1+C/v:=by rw [add_div,div_self pv.ne']
    _≤1+C/L:=by linarith [div_le_div_of_nonneg_left pC pL h]
def Hcut (p:Split):ℝ:=3*upper p/4
def Lcut (p:Split):ℝ:=3*lower p/4
def margin (p:Split):ℝ:=min (upper p) (-lower p)/4
theorem cuts (p:Split):allowed p (Hcut p) ∧ allowed p (Lcut p):=by
  have B:=bounds p;unfold Hcut Lcut;constructor <;>constructor <;>linarith [B.1,B.2]
theorem marginBounds (p:Split):0<margin p ∧ margin p≤upper p/4 ∧ margin p≤ -lower p/4:=by
  have B:=bounds p;unfold margin;exact ⟨div_pos (lt_min B.2 (neg_pos.mpr B.1)) (by norm_num),by linarith [min_le_left (upper p) (-lower p)],by linarith [min_le_right (upper p) (-lower p)]⟩
def capHi (p:Split):ℝ:=Real.log (1+(a p+b p)/(b p-Real.sin (Hcut p)))
def capLo (p:Split):ℝ:=Real.log (1+(a p+b p)/(a p+Real.sin (Lcut p)))
def cap (p:Split):ℝ:=max (capHi p) (capLo p)
theorem cap_nonneg (p:Split):0≤cap p:=by
  have P:=cospos p;have h:=sin_range (cuts p).1
  apply le_trans _ (le_max_left _ _);unfold capHi;apply Real.log_nonneg
  linarith [div_nonneg (add_nonneg P.1.le P.2.le) (sub_nonneg.mpr h.2.le)]
theorem param_upper {p:Region}{q c:ℝ}(hc0:allowed p c)(h:allowed p q)(hc:q≤c)(s:ℝ):radK p s q≤Real.log (1+(a p+b p)/(b p-Real.sin c)):=by
  have sr:=sin_range hc0;have r:=sin_range h
  have si:Real.sin q≤Real.sin (c):=Real.strictMonoOn_sin.monotoneOn ⟨(angles h).1.le,(angles h).2.le⟩ ⟨(angles hc0).1.le,(angles hc0).2.le⟩ hc
  have P:=sumpos p;obtain ⟨u,d⟩:=pole_regular h s;have E:=abs_le.mp (shiftGap p (sa s q))
  have gap:=poleGap (b p) s q (abs_b_le p)
  rw [abs_of_pos (sub_pos.mpr r.2)] at gap
  rw [radFormula h]
  exact logCap (norm_pos_iff.mpr d) (norm_pos_iff.mpr u) (sub_pos.mpr sr.2) P.le (by linarith) E.2
theorem param_lower {p:Region}{q c:ℝ}(hc0:allowed p c)(h:allowed p q)(hc:c≤q)(s:ℝ): -Real.log (1+(a p+b p)/(a p+Real.sin c))≤radK p s q:=by
  have sr:=sin_range hc0;have r:=sin_range h
  have si:Real.sin (c)≤Real.sin q:=Real.strictMonoOn_sin.monotoneOn ⟨(angles hc0).1.le,(angles hc0).2.le⟩ ⟨(angles h).1.le,(angles h).2.le⟩ hc
  have P:=sumpos p;obtain ⟨u,d⟩:=pole_regular h s;have E:=abs_le.mp (shiftGap p (sa s q))
  have gap:=poleGap (-a p) s q (by rw [abs_neg];exact abs_a_le p)
  rw [abs_of_neg (by linarith [r.1]:-a p-Real.sin q<0)] at gap
  have b:Real.log ‖pole (b p) (sa s q)‖-Real.log ‖pole (-a p) (sa s q)‖≤Real.log (1+(a p+b p)/(a p+Real.sin c)):=
    logCap (norm_pos_iff.mpr u) (norm_pos_iff.mpr d) (by linarith [sr.1]) P.le (by linarith) (by linarith [E.1])
  rw [radFormula h];linarith
theorem radial_upper {p:Split}{q:ℝ}(h:allowed p q)(hc:q≤Hcut p)(s:ℝ):radK p s q≤cap p:=(param_upper (cuts p).1 h hc s).trans (le_max_left _ _)
theorem radial_lower {p:Split}{q:ℝ}(h:allowed p q)(hc:Lcut p≤q)(s:ℝ): -cap p≤radK p s q:=(neg_le_neg (le_max_right _ _)).trans (param_lower (cuts p).2 h hc s)
theorem diagonal_rad {p:Region}{q:ℝ}(h:allowed p q):radK p 0 q=Real.log ((a p+Real.sin q)/(b p-Real.sin q)):=by
  have E(c:ℝ):pole c (sa 0 q)=((c-Real.sin q:ℝ):ℂ)*I:=by
    apply Complex.ext
    · rw [pole_re];simp [Complex.mul_re]
    · rw [pole_im];simp [Complex.mul_im,Complex.sin_ofReal_re]
  have P:=sin_range h
  rw [radFormula h,E,E,norm_mul,norm_mul,Complex.norm_I,mul_one,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr P.2),abs_of_neg (by linarith [P.1]:-a p-Real.sin q<0),show -(-a p-Real.sin q)=a p+Real.sin q by ring,Real.log_div (by linarith [P.1]) (sub_pos.mpr P.2).ne']
#print axioms radial_upper
#print axioms radial_lower
#print axioms diagonal_rad
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
