import AdS4CFT3.ThermalConformalMatch
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Radial distributional ladder in h=cosh r. In particular Δ=2 has
a derivative of the cone delta, not the zero off-cone commutator. Boundary
terms at the radial tip h=1 are retained before taking the regulator limit. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

def unitRadial (c:ℂ)(h:ℝ):ℂ:=(2*((h:ℂ)+c))⁻¹
def radialJump (n:ℕ)(t σ h:ℝ):ℂ:=I*((unitRadial (Complex.cosh (stripZ t σ)) h)^n-(unitRadial (Complex.cosh (stripZ t (-σ))) h)^n)

lemma stripPrimary_nat (n:ℕ)(t r σ:ℝ):
    stripPrimary (n:ℝ) r (stripZ t σ)=(unitRadial (Complex.cosh (stripZ t σ)) (Real.cosh r))^n:=by
  have Q:stripPrimary (n:ℝ) r (stripZ t σ)=(stripPrimary 1 r (stripZ t σ))^n:=by
    unfold stripPrimary stripBlock;simp only[Complex.ofReal_neg,Complex.ofReal_natCast,Complex.ofReal_one,Complex.cpow_neg_one,Complex.cpow_neg,Complex.cpow_natCast,mul_pow,inv_pow,pow_one,Complex.cpow_one]
  rw[Q,stripPrimary_one,unitRadial,add_comm]

lemma radial_cosh_im (t σ:ℝ):(Complex.cosh (stripZ t σ)).im=coneWidth t σ:=by
  rw[complex_cylinder_cosh];simp only[Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,mul_one,add_zero,zero_add];rfl
lemma radial_den_ne {c:ℂ}(hc:c.im≠0)(h:ℝ):2*((h:ℂ)+c)≠0:=by
  apply mul_ne_zero (by norm_num);intro E;have W:=congrArg Complex.im E;apply hc;simpa using W
lemma unitRadial_smooth {c:ℂ}(hc:c.im≠0):ContDiff ℝ 1 (unitRadial c):=by unfold unitRadial;apply ContDiff.inv _ (radial_den_ne hc);exact contDiff_const.mul (Complex.ofRealCLM.contDiff.add contDiff_const)
lemma unitRadial_deriv {c:ℂ}(hc:c.im≠0)(h:ℝ):HasDerivAt (unitRadial c) (-2*(unitRadial c h)^2) h:=by
  have D:HasDerivAt (fun h:ℝ=>(2:ℂ)*((h:ℂ)+c)) 2 h:=by
    have O:HasDerivAt (fun h:ℝ=>(h:ℂ)) 1 h:=by simpa using (hasDerivAt_id h).ofReal_comp
    simpa using (O.add_const c).const_mul (2:ℂ)
  apply (D.inv (radial_den_ne hc h)).congr_deriv;unfold unitRadial;rw[inv_pow];ring
lemma radialPower_deriv {c:ℂ}(hc:c.im≠0)(n:ℕ)(h:ℝ):
    HasDerivAt (fun y:ℝ=>(unitRadial c y)^n) (-2*(n:ℂ)*(unitRadial c h)^(n+1)) h:=by
  induction n with
  | zero=>simpa using hasDerivAt_const h (1:ℂ)
  | succ n IH=>
    simp only[pow_succ, Nat.cast_add,Nat.cast_one];apply (IH.mul (unitRadial_deriv hc h)).congr_deriv;simp only[pow_succ];ring
lemma cone_width_pair {t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi):
    (Complex.cosh (stripZ t σ)).im≠0 ∧ (Complex.cosh (stripZ t (-σ))).im≠0:=by
  have P:0<coneWidth t σ:=mul_pos (Real.sinh_pos_iff.mpr ht) (Real.sin_pos_of_pos_of_lt_pi hσ.1 hσ.2)
  rw[radial_cosh_im,radial_cosh_im];exact ⟨P.ne',by simpa [coneWidth] using P.ne'⟩
lemma radialJump_deriv {t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi)(n:ℕ)(h:ℝ):
    HasDerivAt (radialJump n t σ) (-2*(n:ℂ)*radialJump (n+1) t σ h) h:=by
  obtain ⟨A,B⟩:=cone_width_pair ht hσ;apply (((radialPower_deriv A n h).sub (radialPower_deriv B n h)).const_mul I).congr_deriv;unfold radialJump;ring
lemma radialJump_smooth {t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi)(n:ℕ):ContDiff ℝ 1 (radialJump n t σ):=by
  obtain ⟨A,B⟩:=cone_width_pair ht hσ;unfold radialJump;exact contDiff_const.mul (((unitRadial_smooth A).pow n).sub ((unitRadial_smooth B).pow n))

lemma radialJump_one {t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi){h:ℝ}(hh:1≤h):
    radialJump 1 t σ h=Complex.ofReal (cauchyWindow (coneCenter t σ) (coneWidth t σ) h):=by
  let r:=Real.arcosh h;have R:Real.cosh r=h:=Real.cosh_arcosh hh
  have E:=conformal_regulator t r σ (mul_pos (Real.sinh_pos_iff.mpr ht) (Real.sin_pos_of_pos_of_lt_pi hσ.1 hσ.2))
  change I*((unitRadial (Complex.cosh (stripZ t σ)) h)^1-(unitRadial (Complex.cosh (stripZ t (-σ))) h)^1)=_
  rw[←R];simpa only[←stripPrimary_nat,Nat.cast_one] using E

/-- The exact tip term in the Δ=2 integration by parts. It tends to zero
at each fixed t>0 but may not be discarded before time integration. -/
theorem radial_ibp_two {t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi){F:ℝ→ℂ}(hF:ContDiff ℝ 1 F)(hs:HasCompactSupport F):
    2*(∫h in Ioi (1:ℝ),F h*radialJump 2 t σ h)=F 1*radialJump 1 t σ 1+∫h in Ioi (1:ℝ),deriv F h*radialJump 1 t σ h:=by
  let J:=radialJump 1 t σ;let K:=radialJump 2 t σ
  have CJ:ContDiff ℝ 1 J:=radialJump_smooth ht hσ 1
  have CK:Continuous K:=(radialJump_smooth ht hσ 2).continuous
  let P:=fun x:ℝ=>F x*J x
  have CP:ContDiff ℝ 1 P:=hF.mul CJ
  have HP:HasCompactSupport P:=hs.mul_right
  have D(x:ℝ):deriv P x=deriv F x*J x-2*(F x*K x):=by
    have G:=((hF.differentiable (by norm_num) x).hasDerivAt.mul (radialJump_deriv ht hσ 1 x)).deriv
    change deriv P x=_ at G;rw[G];unfold J K;push_cast;ring
  have A:IntegrableOn (fun x:ℝ=>deriv F x*J x) (Ioi 1):=((hF.continuous_deriv (by norm_num)).mul CJ.continuous).integrable_of_hasCompactSupport hs.deriv.mul_right |>.integrableOn
  have B:IntegrableOn (fun x:ℝ=>F x*K x) (Ioi 1):=(hF.continuous.mul CK).integrable_of_hasCompactSupport hs.mul_right |>.integrableOn
  have V:=HP.integral_Ioi_deriv_eq CP 1
  simp_rw[D] at V;rw[integral_sub A (B.const_mul 2),integral_const_mul] at V
  change 2*(∫x in Ioi (1:ℝ),F x*K x)=P 1+∫x in Ioi (1:ℝ),deriv F x*J x
  linear_combination -V

theorem fixed_time_derivative_delta {t:ℝ}(ht:0<t){F:ℝ→ℂ}(hF:ContDiff ℝ 1 F)(hs:HasCompactSupport F):
    Tendsto (fun σ=>∫h in Ioi (1:ℝ),F h*radialJump 2 t σ h) (𝓝[<] Real.pi) (𝓝 ((Real.pi:ℂ)/2*deriv F (Real.cosh t))):=by
  have CF:=hF.continuous_deriv (by norm_num)
  obtain ⟨C,H⟩:=(hs.deriv.isCompact_range CF).exists_bound_of_continuousOn (f:=id) continuousOn_id
  have J:=conformal_cone_delta ht CF.measurable C (fun h=>H _ ⟨h,rfl⟩) CF.continuousAt
  have Z:coneWidth t Real.pi=0:=by simp[coneWidth]
  have Y:coneCenter t Real.pi=Real.cosh t:=by simp[coneCenter]
  have V:1-Real.cosh t≠0:=sub_ne_zero.mpr (Real.one_lt_cosh.mpr ht.ne').ne
  have A:Continuous (coneCenter t):=by unfold coneCenter;fun_prop
  have B:Continuous (coneWidth t):=by unfold coneWidth;fun_prop
  have L:ContinuousAt (fun σ:ℝ=>cauchyWindow (coneCenter t σ) (coneWidth t σ) 1) Real.pi:=by
    unfold cauchyWindow;refine B.continuousAt.div (((continuousAt_const.sub A.continuousAt).pow 2).add (B.continuousAt.pow 2)) ?_
    rw[Z,Y];simp[V]
  have LC:ContinuousAt (fun σ:ℝ=>Complex.ofReal (cauchyWindow (coneCenter t σ) (coneWidth t σ) 1)) Real.pi:=Complex.continuous_ofReal.continuousAt.comp L
  have D:=LC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio Real.pi))
  have Z0:Complex.ofReal (cauchyWindow (coneCenter t Real.pi) (coneWidth t Real.pi) 1)=0:=by rw[cauchyWindow,Z,zero_div,Complex.ofReal_zero]
  change Tendsto (fun σ:ℝ=>Complex.ofReal (cauchyWindow (coneCenter t σ) (coneWidth t σ) 1)) (𝓝[<] Real.pi) (𝓝 (Complex.ofReal (cauchyWindow (coneCenter t Real.pi) (coneWidth t Real.pi) 1))) at D
  rw[Z0] at D
  have G:=((D.const_mul (F 1)).add J).div_const (2:ℂ)
  simp only[mul_zero,zero_add] at G
  convert G.congr' (f₂:=fun σ=>∫h in Ioi (1:ℝ),F h*radialJump 2 t σ h) (by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with σ hσ
    have T:=radial_ibp_two ht hσ hF hs;rw[radialJump_one ht hσ (le_refl 1)] at T
    have U:(∫h in Ioi (1:ℝ),deriv F h*radialJump 1 t σ h)=∫h in Ioi (1:ℝ),deriv F h*Complex.ofReal (cauchyWindow (coneCenter t σ) (coneWidth t σ) h):=by apply setIntegral_congr_fun measurableSet_Ioi;intro h hh;dsimp only;rw[radialJump_one ht hσ (le_of_lt hh)]
    rw[U] at T;linear_combination -T/2) using 1 <;> ring

#print axioms radial_ibp_two
#print axioms fixed_time_derivative_delta
end
end AdS4CFT3.Scalar.Thermal
