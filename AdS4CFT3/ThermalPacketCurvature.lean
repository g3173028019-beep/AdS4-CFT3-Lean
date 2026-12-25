import AdS4CFT3.ThermalPacketRate
import AdS4CFT3.ThermalRobinBend

/-! The curvature of the unstable continuum edge at arbitrary growing
frequency, not merely its critical zero-frequency tangent. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def edgeRatio (s g:ℝ)(z:ℂ):ℂ:=criticalRatio s ((g:ℂ)+z)
def edgeSlope (s g:ℝ):ℝ:=mixedPref s*(2*edgeRatio s g 0*deriv (edgeRatio s g) 0).re
def edgeBend (s g:ℝ):ℝ:=mixedPref s*((deriv (edgeRatio s g) 0)^2-2*edgeRatio s g 0*secondGerm (edgeRatio s g) 0).re
def edgeD (s g:ℝ):ℝ:=edgeBend s g/edgeSlope s g
lemma edge_shift (s g t k:ℝ):edgeRatio s g (vertical t k)=criticalRatio s (vertical (g+t) k):=by
  unfold edgeRatio vertical;congr 1;push_cast;ring
lemma edge_pair (s k g y:ℝ):euclidRobin s k (g+y)=mixedPref s*(edgeRatio s g (vertical y k)*edgeRatio s g (vertical y (-k))).re:=by
  rw[euclid_cr_pair,edge_shift,edge_shift]
lemma edge_axis (s g:ℝ):euclidRobin s 0 g=mixedPref s*(edgeRatio s g 0^2).re:=by
  have H:=edge_pair s 0 g 0;simpa only[add_zero,vertical,Complex.ofReal_zero,mul_zero,neg_zero,zero_add,pow_two] using H
lemma edgeAnalytic {s g:ℝ}(S:0<s)(A:0<abscissa s g):AnalyticAt ℂ (edgeRatio s g) 0:=by
  have X:0<((abscissa s 0:ℂ)+(g:ℂ)/2).re:=by rw[←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_div,←Complex.ofReal_add,Complex.ofReal_re];unfold abscissa at *;linarith
  have P:=cr_analytic S X
  have C:AnalyticAt ℂ (fun z:ℂ=>(g:ℂ)+z) 0:=analyticAt_const.add analyticAt_id
  have Q:AnalyticAt ℂ (criticalRatio s) ((g:ℂ)+0):=by simpa only[add_zero] using P
  exact Q.comp C
lemma edgeSlope_deriv {s g:ℝ}(S:0<s)(A:0<abscissa s g):edgeSlope s g=deriv (euclidRobin s 0) g:=by
  have X:0<((abscissa s 0:ℂ)+(g:ℂ)/2).re:=by rw[←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_div,←Complex.ofReal_add,Complex.ofReal_re];unfold abscissa at *;linarith
  have H:HasDerivAt (fun z:ℂ=>(g:ℂ)+z) 1 0:=by simpa only[id_eq] using (hasDerivAt_id (0:ℂ)).const_add (g:ℂ)
  have F:=((cr_analytic S X).differentiableAt.hasDerivAt.comp_of_eq 0 H (add_zero (g:ℂ)).symm).deriv
  have D:deriv (edgeRatio s g) 0=deriv (criticalRatio s) (g:ℂ):=by
    change deriv (fun z:ℂ=>criticalRatio s ((g:ℂ)+z)) 0=_
    simpa only[Function.comp_def,mul_one] using F
  rw[(euclid_cr_deriv (xi:=0) S A).deriv,edgeSlope,D];simp only[vertical,Complex.ofReal_zero,mul_zero,neg_zero,add_zero,edgeRatio]
  congr 2;ring
lemma edgeSlope_neg {s g:ℝ}(S:0<s)(U:s<1)(G:0<g):edgeSlope s g<0:=by rw[edgeSlope_deriv S (by unfold abscissa;linarith)];exact mode_euclid_deriv_neg S U 0 G

lemma edge_parabola {s g:ℝ}(S:0<s)(A:0<abscissa s g)(m:ℝ):
    Tendsto (fun t:ℝ=>(euclidRobin s t (g+m*t^2)-euclidRobin s 0 g)/t^2) (𝓝[≠]0)
      (𝓝 (edgeBend s g+m*edgeSlope s g)):=by
  let f:=edgeRatio s g;have C:ContinuousAt (fun t:ℝ=>mixedPref s*(parabolaCoeff f m t).re) 0:=
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (f:=parabolaCoeff f m) (parabola_cont (edgeAnalytic S A) m))
  have V:mixedPref s*(parabolaCoeff f m 0).re=edgeBend s g+m*edgeSlope s g:=by
    rw[parabola_origin,show 2*(m:ℂ)*f 0*deriv f 0+(deriv f 0)^2-2*f 0*secondGerm f 0=(m:ℂ)*(2*f 0*deriv f 0)+((deriv f 0)^2-2*f 0*secondGerm f 0) by ring,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change _=mixedPref s*((deriv f 0)^2-2*f 0*secondGerm f 0).re+m*(mixedPref s*(2*f 0*deriv f 0).re);ring
  rw[←V];apply (C.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht;have T:t≠0:=ht
  have H:=congrArg Complex.re (parabola_exact f m t)
  have RM(x:ℝ)(z:ℂ):((x:ℂ)*z).re=x*z.re:=by simp [Complex.mul_re]
  rw[Complex.sub_re,←Complex.ofReal_pow,RM] at H
  rw[edge_pair,edge_axis];change mixedPref s*(parabolaCoeff f m t).re=(mixedPref s*(f _*f _).re-mixedPref s*(f 0^2).re)/t^2
  field_simp[T];linear_combination -(mixedPref s)*H

lemma edge_bend_bound {s g t:ℝ}(S:0<s)(U:s<1)(X:0<abscissa s g)(T:t≠0):
    (euclidRobin s t g-euclidRobin s 0 g)/t^2≤mixedPref s*bendBound s (abscissa s g) t:=by
  let x:=abscissa s g;have P:0<(x+s)^2:=sq_pos_of_pos (add_pos X S)
  have D:0<(x+s)^2+(t/2)^2:=by positivity
  have V:=vert_gap S X (t/2)
  have E:bendBound s x t*t^2=(ratioR s (x+1))^2*((x+s)^2-x^2)*(t/2)^2/((x+s)^2*((x+s)^2+(t/2)^2)):=by unfold bendBound;field_simp[P.ne',D.ne'] <;> ring
  rw[←E] at V;apply (div_le_iff₀ (sq_pos_of_ne_zero T)).mpr
  rw[euclid_edge,euclidRobin,shifted_vert];change mixedPref s*‖ratioC s (vertical x (t/2))‖^2-mixedPref s*(ratioR s x)^2≤mixedPref s*bendBound s x t*t^2
  nlinarith only[mul_le_mul_of_nonpos_left V (mixedPref_neg S U).le]
lemma edgeBend_neg {s g:ℝ}(S:0<s)(U:s<1)(X:0<abscissa s g):edgeBend s g<0:=by
  let x:=abscissa s g;have V:=edge_parabola S X 0;simp only[zero_mul,add_zero] at V
  have C:ContinuousAt (fun t:ℝ=>mixedPref s*bendBound s x t) 0:=by unfold bendBound;fun_prop (disch:=positivity)
  have L:=le_of_tendsto_of_tendsto V (C.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))) (show ∀ᶠ t:ℝ in 𝓝[≠]0,(euclidRobin s t g-euclidRobin s 0 g)/t^2≤mixedPref s*bendBound s x t from by filter_upwards [self_mem_nhdsWithin] with t h using edge_bend_bound S U X (show t≠0 from h))
  exact L.trans_lt (mul_neg_of_neg_of_pos (mixedPref_neg S U) (bendBound_pos S X 0))
lemma edgeD_pos {s g:ℝ}(S:0<s)(U:s<1)(G:0<g):0<edgeD s g:=
  div_pos_of_neg_of_neg (edgeBend_neg S U (by unfold abscissa;linarith)) (edgeSlope_neg S U G)
#print axioms edge_parabola
end
end AdS4CFT3.Scalar.Thermal
