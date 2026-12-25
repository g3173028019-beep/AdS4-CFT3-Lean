import AdS4CFT3.ScalarRobinCut
import Mathlib.Analysis.Complex.RemovableSingularity

/-! A pole-subtracted logarithmic strip contour for the Stieltjes
representation of the mixed two-point function. The derivative slope
removes the artificial pole at e^z=1 without assuming residues. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def weightedExp (a:ℝ)(z:ℂ):=Complex.exp ((a:ℂ)*z)
private def expSlope (a:ℝ):ℂ→ℂ:=dslope (weightedExp a) 0
private theorem expSlope_formula (a:ℝ){z:ℂ}(hz:z≠0):expSlope a z=(weightedExp a z-1)/z := by
  simp only[expSlope,dslope_of_ne _ hz,slope_def_field,sub_zero,weightedExp,mul_zero,Complex.exp_zero]
private theorem expSlope_diff (a:ℝ):Differentiable ℂ (expSlope a) := by
  apply differentiableOn_univ.mp;apply (Complex.differentiableOn_dslope (s:=univ) univ_mem).2
  unfold weightedExp;fun_prop

def stripResolvent (s f a:ℝ)(z:ℂ):ℂ:=((f:ℂ)+(a:ℂ)*weightedExp s z)⁻¹
def stripKernel (s f a:ℝ)(z:ℂ):ℂ:=
  -(a:ℂ)/((f:ℂ)+a)*Complex.exp z*stripResolvent s f a z*expSlope s z/expSlope 1 z

private theorem exp_not_one {z:ℂ}(hz:z≠0)(hb:-π≤z.im)(ht:z.im≤π):Complex.exp z≠1 := by
  intro he
  by_cases hLo:z.im= -π
  · have h:=congrArg Complex.re he;rw[Complex.exp_re,hLo,Real.cos_neg,Real.cos_pi,Complex.one_re] at h;linarith[Real.exp_pos z.re]
  · have hh:=congrArg Complex.log he
    rw[Complex.log_exp (lt_of_le_of_ne hb (Ne.symm hLo)) ht,Complex.log_one] at hh;exact hz hh

private theorem expSlope_one_ne {z:ℂ}(hb:-π≤z.im)(ht:z.im≤π):expSlope 1 z≠0 := by
  by_cases hz:z=0
  · subst z;rw[expSlope,dslope_same,show weightedExp 1=Complex.exp by funext w;simp[weightedExp],Complex.deriv_exp,Complex.exp_zero];exact one_ne_zero
  · rw[expSlope_formula _ hz];apply div_ne_zero _ hz
    change Complex.exp ((1:ℝ)*z)-1≠0
    rw[Complex.ofReal_one,one_mul];exact sub_ne_zero.mpr (exp_not_one hz hb ht)

theorem exp_den_ne {s f a:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a){z:ℂ}(hb:-π≤z.im)(hu:z.im≤π):
    (f:ℂ)+(a:ℂ)*weightedExp s z≠0 := by
  let Z:ℂ:=(s:ℂ)*z
  have hZ:Z.im=s*z.im:=by simp only[Z,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have hu':Z.im<π:=by rw[hZ];linarith[mul_le_mul_of_nonneg_left hu hs.le,mul_lt_mul_of_pos_right ht pi_pos]
  have hb':-π<Z.im:=by rw[hZ];linarith[mul_le_mul_of_nonneg_left hb hs.le,mul_lt_mul_of_pos_right ht pi_pos]
  intro H
  change (f:ℂ)+(a:ℂ)*Complex.exp Z=0 at H
  have hI:=congrArg Complex.im H
  simp only[Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero,zero_add,Complex.zero_im,Complex.exp_im] at hI
  have hsin:sin Z.im=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left ha.ne')).resolve_left (exp_pos _).ne'
  have hZ0:Z.im=0:=by
    rcases lt_trichotomy Z.im 0 with hn | he | hp
    · exact False.elim ((sin_neg_of_neg_of_neg_pi_lt hn hb').ne hsin)
    · exact he
    · exact False.elim ((sin_pos_of_pos_of_lt_pi hp hu').ne' hsin)
  have hR:=congrArg Complex.re H
  simp only[Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re,Complex.exp_re,hZ0,cos_zero,mul_one] at hR
  linarith[mul_pos ha (exp_pos Z.re)]

theorem stripKernel_diff {s f a:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a){z:ℂ}(hb:-π≤z.im)(hu:z.im≤π):
    DifferentiableAt ℂ (stripKernel s f a) z := by
  have hD:DifferentiableAt ℂ (stripResolvent s f a) z := by
    have H:DifferentiableAt ℂ (fun w:ℂ=>(f:ℂ)+(a:ℂ)*weightedExp s w) z:=by unfold weightedExp;fun_prop
    exact H.inv (exp_den_ne hs ht hf ha hb hu)
  unfold stripKernel;apply DifferentiableAt.div _ (expSlope_diff 1 z) (expSlope_one_ne hb hu)
  exact ((((differentiableAt_const _).mul (Complex.differentiable_exp z)).mul hD).mul (expSlope_diff s z))

/-- Away from the removable artificial point, the contour integrand is
exactly the subtracted resolvent times e^z/(e^z−1). -/
theorem stripKernel_formula {s f a:ℝ}(hf:0<f)(ha:0<a){z:ℂ}(hz:Complex.exp z≠1)(hD:(f:ℂ)+(a:ℂ)*weightedExp s z≠0):
    stripKernel s f a z=(stripResolvent s f a z-((f:ℂ)+a)⁻¹)*Complex.exp z/(Complex.exp z-1) := by
  have hz':z≠0:=by intro e;apply hz;rw[e,Complex.exp_zero]
  have hfa:(f:ℂ)+(a:ℂ)≠0:=by exact_mod_cast (add_pos hf ha).ne'
  unfold stripKernel stripResolvent;rw[expSlope_formula _ hz',expSlope_formula _ hz']
  simp only[weightedExp,Complex.ofReal_one,one_mul] at hD ⊢
  field_simp[hfa,hD,hz',(sub_ne_zero.mpr hz)];ring

def stripEdge (t b:ℝ):ℂ:=(t:ℂ)+(b:ℂ)*Complex.I
@[simp] theorem stripEdge_re (t b:ℝ):(stripEdge t b).re=t:=by simp[stripEdge]
@[simp] theorem stripEdge_im (t b:ℝ):(stripEdge t b).im=b:=by simp[stripEdge]

private theorem weightedExp_on_edge (s t b:ℝ):weightedExp s (stripEdge t b)=
    ((exp (s*t)*cos (s*b):ℝ):ℂ)+((exp (s*t)*sin (s*b):ℝ):ℂ)*Complex.I := by
  apply Complex.ext
  · simp only[weightedExp,Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,stripEdge_re,stripEdge_im,zero_mul,sub_zero,add_zero,Complex.add_re,Complex.I_re,mul_zero,neg_zero]
  · simp only[weightedExp,Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,stripEdge_re,stripEdge_im,zero_mul,sub_zero,add_zero,Complex.add_im,Complex.I_im,mul_one,zero_add]

private theorem exp_edge (t:ℝ)(σ:ℝ)(hσ:σ=1 ∨ σ= -1):Complex.exp (stripEdge t (σ*π))= -(exp t:ℝ) := by
  have H:=weightedExp_on_edge 1 t (σ*π);simp only[weightedExp,Complex.ofReal_one,one_mul] at H
  rcases hσ with rfl | rfl <;> simpa only[one_mul,neg_one_mul,cos_neg,sin_neg,cos_pi,sin_pi,mul_neg_one,mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_neg] using H

private theorem resolvent_edge (s f a t:ℝ)(σ:ℝ)(hσ:σ=1 ∨ σ= -1):
    stripResolvent s f a (stripEdge t (σ*π))=cutValue s f a (exp t) σ := by
  unfold stripResolvent cutValue cutReal cutImag;rw[weightedExp_on_edge,←Real.exp_mul]
  rcases hσ with rfl | rfl <;> simp only [one_mul,neg_one_mul,mul_neg,cos_neg,sin_neg,show s*π=π*s by ring,show t*s=s*t by ring]
  all_goals congr 1;push_cast;ring

def edgeWeight (t:ℝ):=exp t/(1+exp t)
def edgeDensity (s f a t:ℝ):=density s f a (exp t)*edgeWeight t

private theorem kernel_edge {s f a:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a)(t σ:ℝ)(hσ:σ=1 ∨ σ= -1):
    stripKernel s f a (stripEdge t (σ*π))=(cutValue s f a (exp t) σ-((f:ℂ)+a)⁻¹)*(edgeWeight t:ℂ) := by
  have he:=exp_edge t σ hσ;have hep:0<exp t:=exp_pos _
  have hne:Complex.exp (stripEdge t (σ*π))≠1:=by rw[he];exact_mod_cast (show -(exp t)≠1 by linarith)
  have hZ:(stripEdge t (σ*π)).im∈Icc (-π) π:=by rcases hσ with rfl|rfl <;> simp [pi_pos.le]
  rw[stripKernel_formula hf ha hne (exp_den_ne hs ht hf ha hZ.1 hZ.2),he,resolvent_edge _ _ _ _ _ hσ]
  unfold edgeWeight
  rw[Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,show -((exp t:ℝ):ℂ)-1= -(1+((exp t:ℝ):ℂ)) by ring]
  simp only[div_eq_mul_inv,inv_neg];ring

/-- Unintegrated contour jump across the full log strip. -/
theorem contour_jump {s f a:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a)(t:ℝ):
    stripKernel s f a (stripEdge t (-π))-stripKernel s f a (stripEdge t π)=
      (2*(π:ℂ)*Complex.I)*(edgeDensity s f a t:ℂ) := by
  have h1:=kernel_edge hs ht hf ha t (-1) (Or.inr rfl);have h2:=kernel_edge hs ht hf ha t 1 (Or.inl rfl)
  simp only [one_mul,neg_one_mul] at h1 h2
  have hcut:=cut_discontinuity hs ht ha (exp_pos t) f
  have hpi:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  have hj:cutValue s f a (exp t) (-1)-cutValue s f a (exp t) 1=(density s f a (exp t):ℂ)*(2*(π:ℂ)*Complex.I):=
    (div_eq_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)).mp hcut
  rw[h1,h2];unfold edgeDensity;push_cast;linear_combination (edgeWeight t:ℂ)*hj

/-- Cauchy–Goursat on the exact finite rectangle. The two vertical
contributions are retained, before their large-radius limits are taken. -/
theorem contour_rectangle {s f a:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a)(l r:ℝ):
    (∫t in l..r,stripKernel s f a (stripEdge t (-π)))-(∫t in l..r,stripKernel s f a (stripEdge t π))+
      Complex.I*(∫y in -π..π,stripKernel s f a (stripEdge r y))-
      Complex.I*(∫y in -π..π,stripKernel s f a (stripEdge l y))=0 := by
  let p:=stripEdge l (-π);let q:=stripEdge r π
  have H:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn (stripKernel s f a) p q (by
    intro z hz
    have hh:=hz.2;change z.im∈uIcc p.im q.im at hh
    have hi:z.im∈uIcc (-π) π:=by simpa only[p,q,stripEdge_im] using hh
    rw[uIcc_of_le (by linarith[pi_pos])] at hi
    exact (stripKernel_diff hs ht hf ha hi.1 hi.2).differentiableWithinAt)
  rw[show p.re=l by simp[p],show q.re=r by simp[q],show p.im= -π by simp[p],show q.im=π by simp[q]] at H
  exact H

#print axioms contour_rectangle
#print axioms contour_jump
end
end AdS4CFT3.Scalar.RobinSpectral
