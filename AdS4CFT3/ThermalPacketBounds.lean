import AdS4CFT3.ThermalPacketRadial
import AdS4CFT3.ThermalPacketRate

/-! Uniform radial control on a nonzero finite spectral interval. No mode
normalization is divided out. The same true mixed-boundary bulk radial
profiles enter both the physical spectral synthesis and its norm. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def fieldCap (s:ℝ):ℝ:=∫w in Ioi (0:ℝ),‖betaRay (s:ℂ) (abscissa s 0:ℂ) w‖
lemma fieldCap_nonneg (s:ℝ):0≤fieldCap s:=integral_nonneg fun _=>norm_nonneg _
lemma beta_major {x s:ℝ}{b:ℂ}(B:x≤b.re){w:ℝ}(W:0<w):
    ‖betaRay (s:ℂ) b w‖≤‖betaRay (s:ℂ) (x:ℂ) w‖:=by
  unfold betaRay;rw[norm_mul,norm_mul,posPower_norm _ (show 0<1+w by linarith),posPower_norm _ (show 0<1+w by linarith)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _);apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  simp only[Complex.neg_re,Complex.add_re,Complex.ofReal_re];linarith
lemma euler_uniform {s g:ℝ}(S:0<s)(U:s<1)(k:ℝ)(G:0≤g){u:ℝ}(V:0≤u):
    ‖eulerMode (aMode s k (imaginaryMode g)) (bMode s k (imaginaryMode g)) s u‖≤fieldCap s:=by
  obtain ⟨A,B⟩:=upper_real_parts s k (imaginaryMode g);rw[imaginary_im] at A B
  have X:0<abscissa s 0:=by unfold abscissa;linarith
  have T:abscissa s 0≤(bMode s k (imaginaryMode g)).re:=by unfold abscissa;linarith
  apply norm_integral_le_of_norm_le (betaRay_integrable (A:=(s:ℂ)) (B:=(abscissa s 0:ℂ)) S X).norm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w W
  exact (jet_zero_bound (a:=aMode s k (imaginaryMode g)) (by linarith) _ s V W).trans (beta_major T W)
lemma field_uniform {s g:ℝ}(S:0<s)(U:s<1)(k:ℝ)(G:0≤g){u:ℝ}(V:u∈Ioo 0 1):‖growField s k g u‖≤fieldCap s:=by
  have Q:0≤betaMinus s:=by unfold betaMinus;linarith
  have P:(horizonExp (imaginaryMode g)).re=g/2:=by unfold horizonExp imaginaryMode;simp [Complex.mul_re,Complex.mul_im,Complex.div_re]
  rw[growField,thermalField,norm_mul,radialWeight,norm_mul,posPower_norm _ (sub_pos.mpr V.2),posPower_norm _ V.1,P,Complex.ofReal_re]
  have X:(1-u)^(g/2)≤1:=Real.rpow_le_one (sub_nonneg.mpr V.2.le) (by linarith[V.1]) (by linarith)
  have Y:u^(betaMinus s)≤1:=Real.rpow_le_one V.1.le V.2.le Q
  exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ X (Real.rpow_nonneg V.1.le _) Y)).trans (euler_uniform S U k G V.1.le)
lemma density_uniform {s g a:ℝ}(S:0<s)(U:s<1)(k:ℝ)(A:0<a)(G:a≤g){u:ℝ}(V:u∈Ioo 0 1):
    radialDensity (growField s k g) u≤rbWeight (1-s) a u*(fieldCap s)^2:=by
  rw[grow_density_eq s k g V]
  have F:= (sq_le_sq₀ (norm_nonneg _) (fieldCap_nonneg s)).mpr (euler_uniform S U k (A.le.trans G) V.1.le)
  have P:0<1-u:=sub_pos.mpr V.2
  have D:rbWeight (1-s) g u≤rbWeight (1-s) a u:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge P (by linarith[V.1]) (by linarith)) (Real.rpow_nonneg V.1.le _)
  exact mul_le_mul D F (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg V.1.le _) (Real.rpow_nonneg P.le _))
lemma grow_mass_uniform {s g a:ℝ}(S:0<s)(U:s<1)(k:ℝ)(A:0<a)(G:a≤g):
    radialMass (growField s k g)≤rbMass (1-s) a*(fieldCap s)^2:=by
  have X:0<1-s:=by linarith
  rw[←rbMass_eval X A,←integral_mul_const];exact setIntegral_mono_on (grow_radial_integrable S U k (A.trans_le G)) ((rbWeight_int X A).mul_const _) measurableSet_Ioo (fun u V=>density_uniform S U k A G V)
lemma compactKG_scale (ω:ℂ)(mu lam:ℝ)(F:ℝ→ℂ)(c:ℂ)(u:ℝ):compactKG ω mu lam (fun x=>c*F x) u=c*compactKG ω mu lam F u:=by
  unfold compactKG;rw[deriv_const_mul_field',deriv_const_mul_field];ring
lemma radialMass_scale (F:ℝ→ℂ)(c:ℂ):radialMass (fun u=>c*F u)=‖c‖^2*radialMass F:=by
  unfold radialMass;rw[←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioo;intro u _
  simp only[radialDensity,Complex.normSq_eq_norm_sq,norm_mul,mul_pow];ring

#print axioms grow_mass_uniform
end
end AdS4CFT3.Scalar.Thermal
