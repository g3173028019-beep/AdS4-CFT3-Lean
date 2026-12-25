import AdS4CFT3.BarnesAsym
/-! # Four-positive-parameter Barnes lemma with actual real-line integration
Fourier self-adjointness and asymmetric Fourier inversion give the full
first Barnes lemma, including the nonsymmetric line required by exchange. -/
namespace AdS4CFT3.BarnesFirst
open Real MeasureTheory Set Filter FourierTransform BarnesAsym
open scoped Topology FourierTransform RealInnerProductSpace
noncomputable section
def P (a b c d y:ℝ):=G a y*G b y*G c (-y)*G d (-y)
def B (f:ℝ→ℂ):ℂ:=((1/(2*π):ℝ):ℂ)*∫y:ℝ,f y
def val (a b c d:ℝ):ℝ:=Gamma (a+c)*Gamma (b+d)*Gamma (a+d)*Gamma (b+c)/Gamma (a+b+c+d)

theorem parseval {a b c d:ℝ} (ha:0<a)(hb:0<b)(hc':0<c)(hd:0<d):
    (∫ξ:ℝ,𝓕 (hc a c) ξ*𝓕 (hc b d) ξ)=∫x:ℝ,hc (a+d) (c+b) x:=by
  have H:(∫ξ:ℝ,𝓕 (hc a c) ξ*𝓕 (hc b d) ξ)=∫x:ℝ,hc a c x*𝓕 (𝓕 (hc b d)) x:=by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (hci ha hc') (fti hb hd)
  rw [H];apply integral_congr_ae (.of_forall ?_);intro x
  rw [double hb hd,hc,hc,hc,←Complex.ofReal_mul];congr 1
  unfold h;rw [Real.rpow_add (sigmoid_pos x),Real.rpow_add (sub_pos.mpr (sigmoid_lt_one x))];ring

theorem barnes {a b c d:ℝ} (ha:0<a)(hb:0<b)(hc':0<c)(hd:0<d):
    B (P a b c d)=(val a b c d:ℂ) :=by
  have H:=parseval ha hb hc' hd
  have e (ξ:ℝ):qp a c (-2*π*ξ)*qp b d (-2*π*ξ)=
      P a b c d (-2*π*ξ)/((Gamma (a+c):ℂ)*(Gamma (b+d):ℂ)):=by unfold qp P;ring
  simp_rw [transform ha hc',transform hb hd,e] at H
  rw [integral_div,Measure.integral_comp_mul_left] at H
  simp only [hc,integral_complex_ofReal,mass (add_pos ha hd) (add_pos hc' hb)] at H
  rw [abs_inv,abs_of_neg (show -2*π<0 by linarith [pi_pos]),neg_mul,neg_neg,Complex.real_smul] at H
  have ga:(Gamma (a+c):ℂ)≠0:=by exact_mod_cast (Gamma_pos_of_pos (add_pos ha hc')).ne'
  have gb:(Gamma (b+d):ℂ)≠0:=by exact_mod_cast (Gamma_pos_of_pos (add_pos hb hd)).ne'
  have hp:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  have gi:(Gamma (a+b+c+d):ℂ)≠0:=by exact_mod_cast (Gamma_pos_of_pos (show 0<a+b+c+d by positivity)).ne'
  rw [show a+d+(c+b)=a+b+c+d by ring,show c+b=b+c by ring] at H
  unfold B val;push_cast at H ⊢
  field_simp [ga,gb,gi,hp] at H ⊢
  linear_combination H

theorem integrable {a b c d:ℝ} (ha:0<a)(hb:0<b)(hc':0<c)(hd:0<d): Integrable (P a b c d):=by
  apply Integrable.of_integral_ne_zero
  intro h
  have H:=barnes ha hb hc' hd;rw [B,h,mul_zero] at H
  have hp:0<val a b c d:=by unfold val;positivity
  exact hp.ne (by exact_mod_cast H)
#print axioms barnes
end
end AdS4CFT3.BarnesFirst
