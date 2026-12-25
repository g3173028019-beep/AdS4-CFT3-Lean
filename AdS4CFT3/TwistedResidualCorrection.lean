import AdS4CFT3.TwistedCorrectedArm
/-! # The central phase and the unscaled symmetric Bethe equations
On the naive centered trial the leftover real force is −π in both gauge groups.
After the common π shift all interior *unscaled* logarithmic Bethe residuals
tend to zero. No uniform endpoint control or theorem about exact nearby vacua. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Complex
open scoped Topology
def gaugeSign (side:Bool):ℝ:=if side then 1 else -1
def denom (D w:ℝ):ℝ:=D^2+w^2
theorem denom_pos {D:ℝ}(hD:0<D)(w:ℝ):0<denom D w:=add_pos_of_pos_of_nonneg (sq_pos_of_pos hD) (sq_nonneg _)
theorem pole_pair (z:ℂ)(D w:ℝ):
    (z/slope D (-w)).re+(z/slope D w).re = -2*D*z.re/denom D w ∧
    (z/slope D (-w)).im-(z/slope D w).im = 2*w*z.re/denom D w:=by
  have E (w':ℝ):Complex.normSq (slope D w')=D^2+w'^2:=by rw [Complex.normSq_apply,slope_re];simp [slope];ring
  have A (w':ℝ):(slope D w').im=w':=by simp [slope]
  simp only [Complex.div_re,Complex.div_im,slope_re,E,A,neg_sq,denom];constructor <;>ring
private theorem recover {N i:ℕ}(hN:0<N)(p left:Bool):
    arm (twoSpecies (pickLog p)) left N i=scaleN N*armCorr p left N i-
      scaleN N/2*(twoSpecies (pickLog p) (center N i) 0)-
      pickPart p (residue (center N i)/slope symSpacing (armK left*scaleN N)):=by
  have h:scaleN N≠0:=by unfold scaleN;positivity
  unfold armCorr;field_simp;ring
theorem residue_profile {N i:ℕ}(hi:i<N):(residue (center N i)).re= -symSpacing*symX (origin N i)/2:=by
  have hq:=origin_valid hi
  rw [residue_re (show center N i∈Icc 0 Real.pi from ⟨mul_nonneg Real.pi_pos.le hq.1,
    (mul_le_mul_of_nonneg_left hq.2 Real.pi_pos.le).trans_eq (mul_one _)⟩)]
  unfold center symSpacing symX;ring_nf;norm_num [Real.sq_sqrt] <;>ring
def shiftedLogged (side:Bool)(N i:ℕ):ℂ:=loggedBAE side N i+(Real.pi:ℂ)
theorem residual_formula (side:Bool){N i:ℕ}(hi:i<N)(hi0:0 < i):
    let h:=scaleN N;let D:=symSpacing;let K:=Real.pi/2;let q:=origin N i
    (shiftedLogged side N i).re=cartanPhase side q+gaugeSign side*
      (armCorr false true N i-armCorr false false N i-2*K*(residue (center N i)).re/denom D (K*h)) ∧
    (shiftedLogged side N i).im=armCorr true true N i+armCorr true false N i+
      symX q*K^2*h/denom D (K*h):=by
  dsimp only
  have hN:=Nat.zero_lt_of_lt hi
  have hn:0<scaleN N:=by unfold scaleN;positivity
  have hD:0<symSpacing:=by unfold symSpacing;positivity
  let h:=scaleN N;let D:=symSpacing;let K:=Real.pi/2;let z:=residue (center N i)
  let L:=z/slope D (-(K*h));let R:=z/slope D (K*h)
  let d:=denom D (K*h)
  have hd:0<d:=denom_pos hD _
  obtain ⟨er,ei⟩:=pole_pair z D (K*h)
  change L.re+R.re= -2*D*z.re/d at er;change L.im-R.im=2*(K*h)*z.re/d at ei
  have ps (p b:Bool):arm (twoSpecies (pickLog p)) b N i=
      h*armCorr p b N i-h/2*twoSpecies (pickLog p) (center N i) 0-
      (if b then pickPart p L else pickPart p R):=by
    rw [recover hN p b];cases b <;>simp only [armK,if_true,if_false,Bool.false_eq_true,neg_mul] <;>rfl
  obtain ⟨he,hu⟩:=finite_components side hi hi0
  rw [scaledBAE,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  rw [scaledBAE,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hu
  rw [show Rforce=twoSpecies (pickLog true) from rfl,ps true true,ps true false] at hu
  simp only [Bool.true_eq,if_true,if_false,Bool.false_eq_true,pickPart,Complex.reCLM_apply] at hu
  have eqrL:=ps false true;have eqrR:=ps false false
  change arm Iforce true N i=h*armCorr false true N i-h/2*Iforce (center N i) 0-L.im at eqrL
  change arm Iforce false N i=h*armCorr false false N i-h/2*Iforce (center N i) 0-R.im at eqrR
  rw [eqrL,eqrR] at he
  have hz:z.re= -D*symX (origin N i)/2:=residue_profile hi
  change h*(loggedBAE side N i).im=symX (origin N i)+(h*armCorr true true N i-h/2*Rforce (center N i) 0-L.re)+
    (h*armCorr true false N i-h/2*Rforce (center N i) 0-R.re)+h*Rforce (center N i) 0 at hu
  rw [shiftedLogged,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  constructor
  · change _=cartanPhase side _+gaugeSign side*(armCorr false true N i-armCorr false false N i-2*K*z.re/d)
    have ew: L.im-R.im=h*(2*K*z.re/d):=ei.trans (by ring)
    apply (mul_left_cancel₀ (a:=h) hn.ne')
    cases side <;>simp only [gaugeSign,if_true,Bool.false_eq_true,if_false] at * <;>
      first | linear_combination he+ew | linear_combination he-ew
  · change _=armCorr true true N i+armCorr true false N i+symX (origin N i)*K^2*h/d
    have ed:d=D^2+(K*h)^2:=rfl
    have ie:symX (origin N i)-(L.re+R.re)=h*(symX (origin N i)*K^2*h/d):=by
      rw [er,hz];field_simp [hd.ne'];rw [ed];ring
    apply (mul_left_cancel₀ (a:=h) hn.ne');linear_combination hu+ie
#print axioms residual_formula
end AdS4CFT3.Twisted.RadialBethe
