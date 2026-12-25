import AdS4CFT3.RenyiShapeFGCoordinate
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! # Actual cubic near-boundary tensor coefficients in FG radius
The shear has no quadratic term: the universal term of the response cancels
that of the metric scale factor. The normalizable term is β+2M/3, not β.
All divided remainders are controlled by actual one-sided limits. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.FGC
open Real Filter Set General
open scoped Topology
lemma secant{f:ℝ→ℝ}{a:ℝ}(h:HasDerivAt f a 0):Tendsto (fun u:ℝ=>(f u-f 0)/u) (𝓝[>] 0) (𝓝 a):=by
  apply (hasDerivAt_iff_tendsto_slope_left_right.mp h).2.congr;intro t;rw [slope_def_field,sub_zero]
lemma Ulim(M Q:ℝ):Tendsto (A M Q) (𝓝[>] 0) (𝓝 1):=by
  simpa using (Ader0 M Q).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
lemma Alin(M Q:ℝ):Tendsto (fun u:ℝ=>(A M Q u-1)/u) (𝓝[>] 0) (𝓝 0):=by simpa only [A0] using secant (Ader0 M Q)
lemma cubic(M Q:ℝ):Tendsto (fun u:ℝ=>(A M Q u-1-u^2/2)/u^3) (𝓝[>] 0) (𝓝 (2*M/3)):=by
  have D:HasDerivAt (fun u=>B M Q u*A M Q u) M 0:=by simpa using (BD0 M Q).fun_mul (Ader0 M Q)
  have l:Tendsto (fun u:ℝ=>(B M Q u*A M Q u-1/2)/u) (𝓝[>] 0) (𝓝 M):=by simpa only [B0,A0,mul_one] using secant D
  have df:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (fun t=>A M Q t-1-t^2/2) (2*u*(B M Q u*A M Q u)-u) u:=
    Eventually.of_forall (fun t=>by apply (((AD M Q t).sub_const 1).fun_sub (((hasDerivAt_id' t).fun_pow 2).div_const 2)).congr_deriv;ring)
  have dg:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (fun t:ℝ=>t^3) (3*u^2) u:=Eventually.of_forall (fun t=>by apply ((hasDerivAt_id' t).fun_pow 3).congr_deriv;ring)
  have den:∀ᶠ u:ℝ in 𝓝[>] 0,3*u^2≠0:=by filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt ht))
  have f0:Tendsto (fun u:ℝ=>A M Q u-1-u^2/2) (𝓝[>] 0) (𝓝 0):=by
    simpa only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,sub_zero] using ((Ulim M Q).sub_const 1).sub ((coord0.pow 2).div_const 2)
  have g0:Tendsto (fun u:ℝ=>u^3) (𝓝[>] 0) (𝓝 0):=by simpa using coord0.pow 3
  apply HasDerivAt.lhopital_zero_nhdsGT df dg den f0 g0
  apply ((l.const_mul 2).div_const 3).congr';filter_upwards [self_mem_nhdsWithin] with t ht
  field_simp [(show t≠0 from ne_of_gt ht)] <;> ring
lemma transfer{M Q a:ℝ}{h:ℝ→ℝ}(l:Tendsto (fun u:ℝ=>h u/u^3) (𝓝[>] 0) (𝓝 a)):
    Tendsto (fun u:ℝ=>h u/(z M Q u)^3) (𝓝[>] 0) (𝓝 a):=by
  have ez:Tendsto (E M Q) (𝓝[>] 0) (𝓝 1):=by simpa using (ED M Q 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have k:=l.div (ez.pow 3) (by norm_num);rw [one_pow,div_one] at k
  apply k.congr;intro t;change h t/t^3/(E M Q t)^3=h t/(t*E M Q t)^3;ring
lemma spatial(M Q:ℝ):Tendsto (fun u:ℝ=>(A M Q u-1-(z M Q u)^2/2)/(z M Q u)^3) (𝓝[>] 0) (𝓝 (2*M/3)):=by
  apply transfer
  have l:=(cubic M Q).sub ((Alin M Q).div_const 2);rw [zero_div,sub_zero] at l
  apply l.congr';filter_upwards [self_mem_nhdsWithin] with t ht
  rw [z,mul_pow,sqE];field_simp [(show t≠0 from ne_of_gt ht)] <;> ring
lemma temporal(M Q:ℝ):Tendsto (fun u:ℝ=>(A M Q u*F M Q u-1+(z M Q u)^2/2)/(z M Q u)^3) (𝓝[>] 0) (𝓝 (-4*M/3)):=by
  apply transfer;have l:=(((cubic M Q).sub ((Alin M Q).div_const 2)).sub ((Ulim M Q).const_mul (2*M))).sub ((coord0.mul (Ulim M Q)).const_mul (Q^2))
  rw [show 2*M/3-0/2-2*M*1-Q^2*(0*1)= -4*M/3 by ring] at l
  apply l.congr';filter_upwards [self_mem_nhdsWithin] with t ht
  rw [z,mul_pow,sqE];unfold F;field_simp [(show t≠0 from ne_of_gt ht)] <;> ring
lemma responseU{β:ℝ}{y:ℝ→ℝ}(v:UVcoefficient y β):Tendsto (fun u:ℝ=>(y (1/u)-1+u^2/2)/u^3) (𝓝[>] 0) (𝓝 β):=by
  have l:=v.comp inv0;apply l.congr';filter_upwards [self_mem_nhdsWithin] with t ht
  change (1/t)^3*(y (1/t)-1+1/(2*(1/t)^2))=(y (1/t)-1+t^2/2)/t^3
  field_simp [(show t≠0 from ne_of_gt ht)] <;> ring
lemma shear(M Q:ℝ){β:ℝ}{y:ℝ→ℝ}(v:UVcoefficient y β):
    Tendsto (fun u:ℝ=>(A M Q u*y (1/u)-1)/(z M Q u)^3) (𝓝[>] 0) (𝓝 (β+2*M/3)):=by
  have y3:=responseU v
  have y2:Tendsto (fun u:ℝ=>(y (1/u)-1)/u^2) (𝓝[>] 0) (𝓝 (-1/2)):=by
    have w:=(coord0.mul y3).sub_const (1/2);rw [zero_mul,zero_sub,show -(1/2:ℝ)= -1/2 by norm_num] at w
    apply w.congr';filter_upwards [self_mem_nhdsWithin] with t ht
    field_simp [(show t≠0 from ne_of_gt ht)] <;> ring
  apply transfer
  have h:=(y3.add (cubic M Q)).add ((Alin M Q).mul y2);rw [zero_mul,add_zero] at h
  apply h.congr';filter_upwards [self_mem_nhdsWithin] with t ht
  field_simp [(show t≠0 from ne_of_gt ht)] <;> ring
end AdS4CFT3.Renyi.Shape.FGC
