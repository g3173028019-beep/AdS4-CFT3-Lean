import AdS4CFT3.ThermalRetarded
import AdS4CFT3.ThermalGammaPole
import Mathlib.Analysis.Meromorphic.Complex

/-! Complete frequency-plane pole structure of the hyperbolic AdS₄ black-hole
retarded coefficient. The Riemann/Lorentzian ingoing prescription has already
been realized by an actual KG solution in the upper half-plane. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Filter Set
open scoped Topology
noncomputable section

/-- Units are 2πT=1. Both signs of ξ are included. -/
def qnm (n:ℕ)(s xi:ℝ) : ℂ := (xi:ℂ)-I*(2*(n:ℂ)+1+(s:ℂ))
def slope : ℂ := -I/2
private lemma slope_ne : slope≠0 :=div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero

def normFactor (s:ℝ) : ℂ := Complex.Gamma (-(s:ℂ))/Complex.Gamma (s:ℂ)

lemma symmetric_b (s xi:ℝ) (z:ℂ):bMode s xi z=aMode s (-xi) z:=by unfold bMode aMode gaussA gaussB;push_cast;ring
lemma b_from_a (s xi:ℝ) (z:ℂ):bMode s xi z=aMode s xi z-I*(xi:ℂ):=by unfold bMode aMode gaussA gaussB;ring
lemma even_green (s xi:ℝ):green s (-xi)=green s xi:=by
  funext z;unfold green;simp only[symmetric_b,neg_neg];ring

lemma pole_affine (n:ℕ)(s xi:ℝ)(z:ℂ):aMode s xi z+(s:ℂ)+(n:ℂ)=slope*(z-qnm n s xi):=by
  unfold aMode gaussA betaMinus horizonExp slope qnm
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

lemma arg_eq_negNat_iff (n:ℕ)(s xi:ℝ)(z:ℂ):aMode s xi z+(s:ℂ)= -(n:ℂ) ↔ z=qnm n s xi:=by
  have H:=pole_affine n s xi z
  constructor
  · intro h;rw [h,neg_add_cancel] at H;exact sub_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left slope_ne)
  · rintro rfl;rw[sub_self,mul_zero] at H;exact eq_neg_of_add_eq_zero_left H

lemma arguments_at_qnm (n:ℕ)(s xi:ℝ):aMode s xi (qnm n s xi)= -(n:ℂ)-(s:ℂ) ∧
    bMode s xi (qnm n s xi)= -(n:ℂ)-(s:ℂ)-I*(xi:ℂ) := by
  have A:= (arg_eq_negNat_iff n s xi _).mpr rfl;constructor
  · linear_combination A
  · rw[b_from_a];linear_combination A

private lemma off_lattice {n:ℕ}{s:ℝ}(hs:-1<s)(hS:s<1)(h0:s≠0):
    ∀m:ℕ, -(n:ℂ)-(s:ℂ) ≠ -(m:ℂ) := by
  intro m e;have h:=congrArg Complex.re e;simp at h
  by_cases H:m=n
  · subst m;apply h0;linarith
  · rcases (lt_or_gt_of_ne H) with h'|h'
    · have K:(m:ℝ)+1≤(n:ℝ):=by exact_mod_cast h'
      linarith
    · have K:(n:ℝ)+1≤(m:ℝ):=by exact_mod_cast h'
      linarith

private lemma imaginary_off {z:ℂ}(hz:z.im≠0):∀m:ℕ,z≠ -(m:ℂ):=by
  intro m h;apply hz;rw[h];simp

private lemma nf_ne {s:ℝ}(hs:-1<s)(hS:s<1)(h0:s≠0):normFactor s≠0:=by
  have A:=off_lattice (n:=0) hs hS h0
  have B:=off_lattice (n:=0) (s:=-s) (by linarith) (by linarith) (neg_ne_zero.mpr h0)
  apply div_ne_zero <;> apply Complex.Gamma_ne_zero
  · simpa using A
  · simpa using B

private lemma analytic_a (s xi:ℝ)(z:ℂ):AnalyticAt ℂ (aMode s xi) z:=by unfold aMode gaussA horizonExp;fun_prop
private lemma analytic_b (s xi:ℝ)(z:ℂ):AnalyticAt ℂ (bMode s xi) z:=by unfold bMode gaussB horizonExp;fun_prop
private lemma analytic_inverse_gamma (z:ℂ):AnalyticAt ℂ (fun w:ℂ=>(Complex.Gamma w)⁻¹) z:=
  (Complex.analyticOnNhd_univ_iff_differentiable.mpr Complex.differentiable_one_div_Gamma) z (mem_univ _)
private lemma analytic_gamma_away {z:ℂ}(h:∀m:ℕ,z≠ -(m:ℂ)):AnalyticAt ℂ Complex.Gamma z:=by
  have K:=(analytic_inverse_gamma z).inv (inv_ne_zero (Complex.Gamma_ne_zero h))
  have E:(fun w:ℂ=>(Complex.Gamma w)⁻¹)⁻¹=Complex.Gamma:=by ext w;change ((Complex.Gamma w)⁻¹)⁻¹=_;rw[inv_inv]
  rwa[E] at K

/-- The gamma quotient continues meromorphically to the whole frequency plane. -/
theorem green_meromorphic (s xi:ℝ):Meromorphic (green s xi) := by
  intro z
  have W(w:ℂ→ℂ)(hw:AnalyticAt ℂ w z):MeromorphicAt (fun t=>Complex.Gamma (w t)) z:=(Meromorphic.Gamma (w z)).comp_analyticAt hw
  have A:=analytic_a s xi z;have B:=analytic_b s xi z
  exact ((MeromorphicAt.const (normFactor s) z).mul ((W _ (A.add analyticAt_const)).mul (W _ (B.add analyticAt_const)))).div ((W _ A).mul (W _ B))

/-- No other singularities: even a denominator gamma pole is a zero of its
entire reciprocal, not a pole of the retarded coefficient. -/
theorem green_analytic_off {s xi:ℝ}{z:ℂ}(h:∀n:ℕ,z≠qnm n s xi)(h':∀n:ℕ,z≠qnm n s (-xi)):AnalyticAt ℂ (green s xi) z := by
  have A:=analytic_a s xi z;have B:=analytic_b s xi z
  have α:= (analytic_gamma_away (z:=aMode s xi z+(s:ℂ)) (fun n e=>h n ((arg_eq_negNat_iff ..).mp e))).comp (x:=z) (f:=fun w:ℂ=>aMode s xi w+(s:ℂ)) (A.add (analyticAt_const (v:=(s:ℂ))))
  have β:= (analytic_gamma_away (z:=bMode s xi z+(s:ℂ)) (fun n e=>h' n ((arg_eq_negNat_iff ..).mp (by simpa only[symmetric_b] using e)))).comp (x:=z) (f:=fun w:ℂ=>bMode s xi w+(s:ℂ)) (B.add (analyticAt_const (v:=(s:ℂ))))
  have D:= (((analyticAt_const (v:=normFactor s)).mul (α.mul β)).mul ((analytic_inverse_gamma _).comp (x:=z) (f:=aMode s xi) A)).mul ((analytic_inverse_gamma _).comp (x:=z) (f:=bMode s xi) B)
  have E:(green s xi)=fun w=>normFactor s*(Complex.Gamma (aMode s xi w+(s:ℂ))*Complex.Gamma (bMode s xi w+(s:ℂ)))*(Complex.Gamma (aMode s xi w))⁻¹*(Complex.Gamma (bMode s xi w))⁻¹:=by funext w;simp only[green,normFactor,div_eq_mul_inv,mul_inv];ring
  rw[E];exact D

/-- Laurent coefficient of the +ξ family. Its partner is obtained by ξ↦−ξ. -/
def poleResidue (n:ℕ)(s xi:ℝ):ℂ:=normFactor s*(gammaResidue n/slope*Complex.Gamma (-(n:ℂ)-I*(xi:ℂ)))/
  (Complex.Gamma (-(n:ℂ)-(s:ℂ))*Complex.Gamma (-(n:ℂ)-(s:ℂ)-I*(xi:ℂ)))

theorem simple_qnm_pole (n:ℕ){s xi:ℝ}(hs:-1<s)(hS:s<1)(h0:s≠0)(hx:xi≠0):
    Tendsto (fun z:ℂ=>(z-qnm n s xi)*green s xi z) (𝓝[≠] (qnm n s xi)) (𝓝 (poleResidue n s xi)) ∧ poleResidue n s xi≠0:=by
  let P:=qnm n s xi
  have X:= gamma_affine_pole n slope_ne (fun z=>aMode s xi z+(s:ℂ)) (pole_affine n s xi)
  obtain ⟨V,W⟩:=arguments_at_qnm n s xi
  have U:bMode s xi P+(s:ℂ)= -(n:ℂ)-I*(xi:ℂ):=by dsimp[P];rw[W];ring
  have H:=off_lattice (n:=n) hs hS h0
  have J:=imaginary_off (z:= -(n:ℂ)-I*(xi:ℂ)) (by simpa using hx)
  have K:=imaginary_off (z:= -(n:ℂ)-(s:ℂ)-I*(xi:ℂ)) (by simpa using hx)
  have cont(w:ℂ→ℂ)(x:ℂ)(hw:ContinuousAt w P)(hx':w P=x)(hx'':∀m:ℕ,x≠ -(m:ℂ)):
      Tendsto (fun z=>Complex.Gamma (w z)) (𝓝[≠]P) (𝓝 (Complex.Gamma x)):=by
    rw[←hx'];exact ((Complex.continuousAt_Gamma _ (hx' ▸ hx'')).comp hw).continuousWithinAt.tendsto
  have A:=(analytic_a s xi P).continuousAt;have B:=(analytic_b s xi P).continuousAt
  have L:=( (tendsto_const_nhds (x:=normFactor s)).mul (X.mul (cont _ _ (B.add continuousAt_const) U J))).div ((cont _ _ A V H).mul (cont _ _ B W K)) (mul_ne_zero (Complex.Gamma_ne_zero H) (Complex.Gamma_ne_zero K))
  constructor
  · apply L.congr';filter_upwards with z;change normFactor s*((z-P)*_*_)/(_*_)= (z-P)*green s xi z;unfold green normFactor;simp only[Pi.add_apply];ring
  · exact div_ne_zero (mul_ne_zero (nf_ne hs hS h0) (mul_ne_zero (div_ne_zero (gammaResidue_ne n) slope_ne) (Complex.Gamma_ne_zero J))) (mul_ne_zero (Complex.Gamma_ne_zero H) (Complex.Gamma_ne_zero K))

/-- At zero hyperbolic momentum the two towers coalesce, producing actual
double rather than simple poles. -/
def doubleCoefficient (n:ℕ)(s:ℝ):ℂ:=normFactor s*(gammaResidue n/slope)^2/(Complex.Gamma (-(n:ℂ)-(s:ℂ)))^2

theorem coalesced_qnm_pole (n:ℕ){s:ℝ}(hs:-1<s)(hS:s<1)(h0:s≠0):
    Tendsto (fun z:ℂ=>(z-qnm n s 0)^2*green s 0 z) (𝓝[≠] (qnm n s 0)) (𝓝 (doubleCoefficient n s)) ∧ doubleCoefficient n s≠0:=by
  let P:=qnm n s 0
  have X:= gamma_affine_pole n slope_ne (fun z=>aMode s 0 z+(s:ℂ)) (pole_affine n s 0)
  have V:=(arguments_at_qnm n s 0).1
  have H:=off_lattice (n:=n) hs hS h0
  have Z:ContinuousAt (fun z=>Complex.Gamma (aMode s 0 z)) P:=(Complex.continuousAt_Gamma _ (V ▸ H)).comp (analytic_a s 0 P).continuousAt
  have Z': Tendsto (fun z=>Complex.Gamma (aMode s 0 z)) (𝓝[≠]P) (𝓝 (Complex.Gamma (-(n:ℂ)-(s:ℂ)))):=by rw[←V];exact Z.continuousWithinAt.tendsto
  have L:=((tendsto_const_nhds (x:=normFactor s)).mul (X.pow 2)).div (Z'.pow 2) (pow_ne_zero _ (Complex.Gamma_ne_zero H))
  constructor
  · apply L.congr';filter_upwards with z;change normFactor s*((z-P)*_)^2/_^2=(z-P)^2*green s 0 z;unfold green normFactor;simp only[symmetric_b,neg_zero];ring
  · exact div_ne_zero (mul_ne_zero (nf_ne hs hS h0) (pow_ne_zero _ (div_ne_zero (gammaResidue_ne n) slope_ne))) (pow_ne_zero _ (Complex.Gamma_ne_zero H))

#print axioms green_analytic_off
#print axioms simple_qnm_pole
#print axioms coalesced_qnm_pole
end
end AdS4CFT3.Scalar.Thermal
