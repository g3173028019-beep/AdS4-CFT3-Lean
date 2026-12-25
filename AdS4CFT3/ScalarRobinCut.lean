import AdS4CFT3.ScalarDoubleTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The physical principal continuation of the double-trace response and
its genuine two-sided boundary values. This module identifies the jump;
the equality of its dispersion integral is a separate result. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def response (s f c:ℝ)(z:ℂ):ℂ:=((f:ℂ)+(c:ℂ)*z^(s:ℂ))⁻¹
def scalarC (s:ℝ):=2*(Gamma (1-s)/Gamma s)
theorem scalarC_pos {s:ℝ}(hs:0<s)(ht:s<1):0<scalarC s:=mul_pos (by norm_num) (div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos hs))
theorem Euclidean_match (s f:ℝ)(ξ:E3):
    response s f (scalarC s) (physicalFrequencySq ξ:ℂ)=(1/robinWeight s f ξ:ℝ) := by
  unfold response;rw[←Complex.ofReal_cpow (frequency_nonneg ξ)]
  unfold robinWeight spectralWeight dtnWeight scalarC;push_cast;rw[one_div];congr 1;ring

private theorem polarForm (z:ℂ)(s:ℝ):z^(s:ℂ)=((‖z‖^s*cos (z.arg*s):ℝ):ℂ)+((‖z‖^s*sin (z.arg*s):ℝ):ℂ)*Complex.I := by
  apply Complex.ext <;> simp only [Complex.cpow_ofReal_re,Complex.cpow_ofReal_im,Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]

private theorem positive_power_im {z:ℂ}{s:ℝ}(hs:0<s)(ht:s<1)(hz:0<z.im):0<(z^(s:ℂ)).im := by
  have hn:z≠0:=by intro H;rw[H] at hz;simp at hz
  have hA:0<z.arg:=by
    have hnn:=Complex.arg_nonneg_iff.mpr hz.le
    refine lt_of_le_of_ne hnn ?_;intro he
    have H:=Complex.sin_arg z;rw[←he,sin_zero] at H
    exact (div_ne_zero hz.ne' (norm_ne_zero_iff.mpr hn)) H.symm
  rw[Complex.cpow_ofReal_im];exact mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr hn) _) (sin_pos_of_pos_of_lt_pi (mul_pos hA hs)
    ((mul_lt_of_lt_one_right hA ht).trans_le (Complex.arg_le_pi z)))
private theorem negative_power_im {z:ℂ}{s:ℝ}(hs:0<s)(ht:s<1)(hz:z.im<0):(z^(s:ℂ)).im<0 := by
  have hn:z≠0:=by intro H;rw[H] at hz;simp at hz
  have hA:z.arg<0:=Complex.arg_neg_iff.mpr hz
  rw[Complex.cpow_ofReal_im];apply mul_neg_of_pos_of_neg (rpow_pos_of_pos (norm_pos_iff.mpr hn) _)
  apply sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_neg_of_pos hA hs)
  linarith [Complex.neg_pi_lt_arg z,mul_pos (neg_pos.mpr hA) (sub_pos.mpr ht)]

theorem no_pole {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c){z:ℂ}(hz:z∈Complex.slitPlane): (f:ℂ)+(c:ℂ)*z^(s:ℂ)≠0 := by
  intro H
  have hi:=congrArg Complex.im H
  simp only[Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero,zero_add,Complex.zero_im] at hi
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · exact (mul_neg_of_pos_of_neg hc (negative_power_im hs ht hn)).ne hi
  · have hreal:0<z.re:=(Complex.mem_slitPlane_iff.mp hz).resolve_right (not_ne_iff.mpr he)
    have hz':z=(z.re:ℂ):=by apply Complex.ext <;> simp[he]
    rw[hz',←Complex.ofReal_cpow hreal.le] at H
    have hh:(f+c*(z.re)^s:ℝ)=0:=by exact_mod_cast H
    linarith[mul_pos hc (rpow_pos_of_pos hreal s)]
  · exact (mul_pos hc (positive_power_im hs ht hp)).ne' hi

theorem analytic_response {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c){z:ℂ}(hz:z∈Complex.slitPlane):
    DifferentiableAt ℂ (response s f c) z := by
  exact ((differentiableAt_const (f:ℂ)).add ((differentiableAt_const (c:ℂ)).mul (differentiableAt_id.cpow_const hz))).inv (no_pole hs ht hf hc hz)

def cutReal (s f c t:ℝ):=f+c*t^s*cos (π*s)
def cutImag (s c t:ℝ):=c*t^s*sin (π*s)
def cutValue (s f c t σ:ℝ):ℂ:=((cutReal s f c t:ℂ)+(σ*cutImag s c t:ℝ)*Complex.I)⁻¹
def density (s f c t:ℝ):=cutImag s c t/(π*((cutReal s f c t)^2+(cutImag s c t)^2))

theorem cutImag_pos {s c t:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(hT:0<t):0<cutImag s c t :=
  mul_pos (mul_pos hc (rpow_pos_of_pos hT _)) (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs) (mul_lt_of_lt_one_right pi_pos ht))
theorem density_pos {s c t:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(hT:0<t)(f:ℝ):0<density s f c t:=by
  have hB:=cutImag_pos hs ht hc hT
  exact div_pos hB (mul_pos pi_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hB)))

private theorem power_boundary {L:Filter ℂ}{t a:ℝ}(ht:0<t)(s:ℝ)(hNorm:Tendsto (fun z:ℂ=>‖z‖) L (𝓝 t))
    (hArg:Tendsto Complex.arg L (𝓝 a)):
    Tendsto (fun z:ℂ=>z^(s:ℂ)) L (𝓝 (((t^s*cos (a*s):ℝ):ℂ)+((t^s*sin (a*s):ℝ):ℂ)*Complex.I)) := by
  have hNr:=(continuousAt_rpow_const t s (Or.inl ht.ne')).tendsto.comp hNorm
  have hC:=(continuous_cos.tendsto _).comp (hArg.mul_const s)
  have hS:=(continuous_sin.tendsto _).comp (hArg.mul_const s)
  have H:=((Complex.continuous_ofReal.tendsto _).comp (hNr.mul hC)).add (((Complex.continuous_ofReal.tendsto _).comp (hNr.mul hS)).mul_const Complex.I)
  exact H.congr (fun z=>(polarForm z s).symm)

private theorem cut_ne {a b:ℝ}(hb:b≠0):(a:ℂ)+(b:ℂ)*Complex.I≠0 := by
  intro H;have h:=congrArg Complex.im H;simp at h;contradiction

/-- Approach the timelike cut at -t, t>0, from either *open germ*;
both are actual limits, not point substitutions on the cut. -/
theorem cut_boundary_limits {s c t:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(hT:0<t)(f:ℝ):
    Tendsto (response s f c) (𝓝[{z:ℂ|0<z.im}] ((-t:ℝ):ℂ)) (𝓝 (cutValue s f c t 1)) ∧
    Tendsto (response s f c) (𝓝[{z:ℂ|z.im<0}] ((-t:ℝ):ℂ)) (𝓝 (cutValue s f c t (-1))) := by
  let q:ℂ:=((-t:ℝ):ℂ)
  have hre:q.re<0:=by change -t<0;linarith
  have him:q.im=0:=rfl
  have hnrm(A:Set ℂ):Tendsto (fun z:ℂ=>‖z‖) (𝓝[A]q) (𝓝 t):=by
    have H:=continuous_norm.continuousWithinAt (x:=q) (s:=A)
    simpa only[q,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hT] using H.tendsto
  have hp:=power_boundary hT s (hnrm {z:ℂ|0<z.im}) ((Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).mono_left (nhdsWithin_mono _ (show {z:ℂ|0<z.im}⊆{z:ℂ|0≤z.im} from fun z hz=>(show 0<z.im from hz).le)))
  have hm:=power_boundary hT s (hnrm {z:ℂ|z.im<0}) (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him)
  have hb:=cutImag_pos hs ht hc hT
  have Hpos:=((hp.const_mul (c:ℂ)).const_add (f:ℂ))
  have Hneg:=((hm.const_mul (c:ℂ)).const_add (f:ℂ))
  have hpa:(f:ℂ)+c*((t^s*cos (π*s):ℝ)+(t^s*sin (π*s):ℝ)*Complex.I)=
      (cutReal s f c t:ℂ)+(cutImag s c t:ℂ)*Complex.I := by unfold cutReal cutImag;push_cast;ring
  have hma:(f:ℂ)+c*((t^s*cos (-π*s):ℝ)+(t^s*sin (-π*s):ℝ)*Complex.I)=
      (cutReal s f c t:ℂ)+((-cutImag s c t:ℝ):ℂ)*Complex.I := by unfold cutReal cutImag;rw[neg_mul,cos_neg,sin_neg];push_cast;ring
  rw[hpa] at Hpos;rw[hma] at Hneg
  unfold response
  exact ⟨by simpa only[q,cutValue,one_mul] using Hpos.inv₀ (cut_ne hb.ne'),
    by simpa only[q,cutValue,neg_one_mul] using Hneg.inv₀ (cut_ne (neg_ne_zero.mpr hb.ne'))⟩

/-- Spectral density as the normalized discontinuity. The sign is fixed
by the negative imaginary part of the upper-sheet Euclidean resolvent. -/
theorem cut_discontinuity {s c t:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(hT:0<t)(f:ℝ):
    (cutValue s f c t (-1)-cutValue s f c t 1)/(2*(π:ℂ)*Complex.I)=(density s f c t:ℂ) := by
  let A:=cutReal s f c t;let B:=cutImag s c t
  have hp:0<B:=cutImag_pos hs ht hc hT
  have hm: (A:ℂ)+((-B:ℝ):ℂ)*Complex.I≠0:=cut_ne (neg_ne_zero.mpr hp.ne')
  have hh:(A:ℂ)+(B:ℂ)*Complex.I≠0:=cut_ne hp.ne'
  have H:(A:ℂ)^2+(B:ℂ)^2≠0:=by exact_mod_cast (add_pos_of_nonneg_of_pos (sq_nonneg A) (sq_pos_of_pos hp)).ne'
  have hpi:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  let X:ℂ:=(A:ℂ)+((-B:ℝ):ℂ)*Complex.I
  let Y:ℂ:=(A:ℂ)+(B:ℂ)*Complex.I
  have hx:X≠0:=hm;have hy:Y≠0:=hh
  have hprod:X*Y=(A:ℂ)^2+(B:ℂ)^2:=by
    dsimp[X,Y];push_cast;ring_nf;rw[Complex.I_sq];ring
  have hdiff:Y-X=2*(B:ℂ)*Complex.I:=by dsimp[X,Y];push_cast;ring
  have hquot:X⁻¹-Y⁻¹=(Y-X)/(X*Y):=by field_simp[hx,hy]
  have hX:cutValue s f c t (-1)=X⁻¹:=by simp only[cutValue,neg_one_mul];rfl
  have hY:cutValue s f c t 1=Y⁻¹:=by simp only[cutValue,one_mul];rfl
  rw[hX,hY,hquot,hprod,hdiff]
  change _=((B/(π*(A^2+B^2)):ℝ):ℂ)
  push_cast;field_simp[Complex.I_ne_zero,hpi,H]

#print axioms analytic_response
#print axioms cut_boundary_limits
#print axioms cut_discontinuity
end
end AdS4CFT3.Scalar.RobinSpectral
