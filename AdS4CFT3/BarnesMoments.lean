import AdS4CFT3.BarnesIntegral
/-! # Orthogonal vector and graviton residues at V = 1
The mean vector vanishes by parity and the quadratic graviton by the exact
second Barnes moment. Thus one may integrate the entire stress-multiplet
residue instead of assuming a separate spin-zero projector. -/
namespace AdS4CFT3.BarnesMoments
open Real MeasureTheory Filter BarnesProfile BarnesIntegral
open scoped ComplexConjugate
noncomputable section
def W (y:ℝ):=‖Complex.Gamma (z (1/4) y)‖^4
def K (a b:ℝ):=Gamma (2*a)*Gamma (2*b)*Gamma (a+b)^2/Gamma (2*(a+b))

theorem gammaInt {a b:ℝ} (ha:0<a) (hb:0<b) : Integrable (gammaPair a b) :=by
  apply Integrable.of_integral_ne_zero
  intro h;have hh:=barnes ha hb;rw [h,mul_zero] at hh
  exact (div_pos (mul_pos (mul_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity)))
    (sq_pos_of_pos (Gamma_pos_of_pos (by positivity)))) (Gamma_pos_of_pos (by positivity))).ne' hh.symm

theorem shift {a:ℝ} (ha:0<a) (b y:ℝ) : gammaPair (a+1) b y=(a^2+y^2)*gammaPair a b y :=by
  have hn:z a y≠0:=by intro he;have h:=congrArg Complex.re he;simp [z,Complex.add_re,Complex.mul_re] at h;linarith
  rw [gammaPair,gammaPair,show z (a+1) y=z a y+1 by unfold z;push_cast;ring,Complex.Gamma_add_one _ hn,norm_mul,mul_pow,square];ring
theorem W_pair (y:ℝ) : gammaPair (1/4) (1/4) y=W y:=by unfold W gammaPair;ring
theorem Wint : Integrable W:=by
  rw [show W=gammaPair (1/4) (1/4) from funext (fun y=>(W_pair y).symm)]
  exact gammaInt (by norm_num) (by norm_num)

theorem int_sq : Integrable (fun y:ℝ=>y^2*W y) :=by
  have h:=gammaInt (show (0:ℝ)<1/4+1 by norm_num) (show (0:ℝ)<1/4 by norm_num)
  apply (h.sub (Wint.const_mul ((1/4:ℝ)^2))).congr
  apply Eventually.of_forall;intro y
  simp only [Pi.sub_apply,shift (show (0:ℝ)<1/4 by norm_num),W_pair];ring

theorem int_linear : Integrable (fun y:ℝ=>y*W y) :=by
  apply (Wint.add int_sq).mono' (aestronglyMeasurable_id.mul Wint.1)
  apply Eventually.of_forall;intro y
  have hw:0≤W y:=by unfold W;positivity
  change ‖y*W y‖≤W y+y^2*W y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw];nlinarith [mul_nonneg (sq_nonneg (|y|-1)) hw,sq_abs y,abs_nonneg y]

theorem W_even (y:ℝ) : W (-y)=W y :=by
  have hc (a:ℝ) : z a (-y)=conj (z a y):=by simp [z]
  rw [W,W,hc,Complex.Gamma_conj,Complex.norm_conj]

theorem moments :
    (1/(2*π))*(∫y:ℝ,W y)=π^2 ∧ (∫y:ℝ,y*W y)=0 ∧
    (1/(2*π))*(∫y:ℝ,y^2*W y)=π^2/32 :=by
  refine ⟨quarter,?_,?_⟩
  · have h:=MeasureTheory.integral_neg_eq_self (fun y:ℝ=>y*W y) (μ:=volume)
    simp only [W_even,neg_mul,integral_neg] at h;linarith
  · have h:=barnes (show (0:ℝ)<1/4+1 by norm_num) (show (0:ℝ)<1/4 by norm_num)
    have he:(∫ y:ℝ,gammaPair (1/4+1) (1/4) y)=(1/4:ℝ)^2*(∫ y:ℝ,W y)+∫y:ℝ,y^2*W y:=by
      simp_rw [shift (show (0:ℝ)<1/4 by norm_num),W_pair,add_mul]
      rw [integral_add (Wint.const_mul _) int_sq,integral_const_mul]
    rw [he] at h
    have g3:Gamma (3/2)=1/2*sqrt π:=by rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
    have g5:Gamma (5/2)=3/2*(1/2*sqrt π):=by rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),g3]
    norm_num [g3,g5,Gamma_one_half_eq,Real.sq_sqrt pi_pos.le] at h
    have q:(1/(2*π))*(∫y:ℝ,W y)=π^2:=quarter
    have hs:=Real.sq_sqrt pi_pos.le
    field_simp [pi_ne_zero] at h q ⊢
    have hp4 : (sqrt π)^4=π^2:=by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,hs]
    rw [hp4,q] at h;nlinarith only [h]

#print axioms moments
end
end AdS4CFT3.BarnesMoments
