import AdS4CFT3.ThermalRobinParabola

/-! The parabolic curvature is strictly negative. This does not follow
merely from an even, strictly decreasing static spectrum: higher powers
could give that sign as well. One interlacing gamma factor supplies a
quantitative positive lower bound on the second-order static change. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

lemma ratio_vertical_zero {s x:ℝ}(S:0<s)(X:0<x):‖ratioC s (vertical x 0)‖=ratioR s x:=by
  rw[vertical,Complex.ofReal_zero,mul_zero,add_zero,ratio_at_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ratioR_pos S X)]
lemma vert_gap {s x:ℝ}(S:0<s)(X:0<x)(y:ℝ):
    (ratioR s (x+1))^2*((x+s)^2-x^2)*y^2/((x+s)^2*((x+s)^2+y^2))≤
      ‖ratioC s (vertical x y)‖^2-(ratioR s x)^2:=by
  have P:0<(x+s)^2:=sq_pos_of_pos (add_pos X S)
  have D:0<(x+s)^2+y^2:=add_pos_of_pos_of_nonneg P (sq_nonneg y)
  have Z: (ratioR s x)^2=(x^2/(x+s)^2)*(ratioR s (x+1))^2:=by
    rw[←ratio_vertical_zero S X,vertical_ratio_step S X 0,mul_pow,vertFactor_sq,ratio_vertical_zero S (add_pos X zero_lt_one)];ring
  have M:ratioR s (x+1) ≤ ‖ratioC s (vertical (x+1) y)‖:=by simpa only[vertical_re] using ratioC_mod (z:=vertical (x+1) y) (by rw[vertical_re];positivity) S
  have M2:=(sq_le_sq₀ (ratioR_pos S (add_pos X zero_lt_one)).le (norm_nonneg _)).mpr M
  rw[Z,vertical_ratio_step S X y,mul_pow,vertFactor_sq]
  have T:=mul_le_mul_of_nonneg_left M2 (div_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) D.le)
  calc _=((x^2+y^2)/((x+s)^2+y^2))*(ratioR s (x+1))^2-x^2/(x+s)^2*(ratioR s (x+1))^2:=by field_simp[P.ne',D.ne'] <;> ring
       _≤_:=sub_le_sub_right T _
def bendBound (s x t:ℝ):ℝ:=(ratioR s (x+1))^2*((x+s)^2-x^2)/(4*(x+s)^2*((x+s)^2+(t/2)^2))
lemma bendBound_pos {s x:ℝ}(S:0<s)(X:0<x)(t:ℝ):0<bendBound s x t:=by
  have D:0<(x+s)^2-x^2:=sub_pos.mpr ((sq_lt_sq₀ X.le (add_pos X S).le).mpr (lt_add_of_pos_right x S))
  unfold bendBound;exact div_pos (mul_pos (sq_pos_of_pos (ratioR_pos S (add_pos X zero_lt_one))) D) (by positivity)
lemma static_bend_bound {s t:ℝ}(S:0<s)(U:s<1)(T:t≠0):
    (euclidRobin s t 0-criticalRobin s)/t^2≤mixedPref s*bendBound s (abscissa s 0) t:=by
  let x:=abscissa s 0;have X:0<x:=by unfold x abscissa;linarith
  have P:0<(x+s)^2:=sq_pos_of_pos (add_pos X S)
  have D:0<(x+s)^2+(t/2)^2:=by positivity
  have V:=vert_gap S X (t/2)
  have E:bendBound s x t*t^2=(ratioR s (x+1))^2*((x+s)^2-x^2)*(t/2)^2/((x+s)^2*((x+s)^2+(t/2)^2)):=by unfold bendBound;field_simp[P.ne',D.ne'] <;> ring
  rw[←E] at V;apply (div_le_iff₀ (sq_pos_of_ne_zero T)).mpr
  rw[euclidRobin,shifted_vert,criticalRobin];change mixedPref s*‖ratioC s (vertical x (t/2))‖^2-mixedPref s*(ratioR s x)^2≤mixedPref s*bendBound s x t*t^2
  nlinarith only [mul_le_mul_of_nonpos_left V (mixedPref_neg S U).le]
theorem staticBend_neg {s:ℝ}(S:0<s)(U:s<1):staticBend s<0:=by
  let x:=abscissa s 0;have X:0<x:=by unfold x abscissa;linarith
  have V:=parabolic_transfer S U 0;simp only[zero_mul,sub_zero] at V
  have C:ContinuousAt (fun t:ℝ=>mixedPref s*bendBound s x t) 0:=by unfold bendBound;fun_prop (disch:=positivity)
  have L:=le_of_tendsto_of_tendsto V (C.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))) (show ∀ᶠ t:ℝ in 𝓝[≠]0,(euclidRobin s t 0-criticalRobin s)/t^2≤mixedPref s*bendBound s x t from by filter_upwards [self_mem_nhdsWithin] with t ht using static_bend_bound S U (show t≠0 from ht))
  exact lt_of_le_of_lt L (mul_neg_of_neg_of_pos (mixedPref_neg S U) (bendBound_pos S X 0))

def relaxD (s:ℝ):ℝ:= -staticBend s/horizonSlope s 0 0
lemma relaxD_pos {s:ℝ}(S:0<s)(U:s<1):0<relaxD s:=div_pos (neg_pos.mpr (staticBend_neg S U)) (horizonSlope_pos S U 0 0)
lemma critical_scaling {s:ℝ}(S:0<s)(U:s<1)(m:ℝ):
    Tendsto (fun t:ℝ=>(euclidRobin s t (m*t^2)-criticalRobin s)/t^2) (𝓝[≠]0) (𝓝 (-horizonSlope s 0 0*(m+relaxD s))):=by
  have V:=parabolic_transfer S U m;convert V using 2;unfold relaxD;field_simp [(horizonSlope_pos S U 0 0).ne'] <;> ring

#print axioms staticBend_neg
end
end AdS4CFT3.Scalar.Thermal
