import AdS4CFT3.ThermalRobinBand

/-! Native small-frequency/small-momentum expansion of the meromorphically
continued thermal transfer along γ=m ξ². A second desingularized difference
of the actual Gamma ratio supplies the finite momentum curvature. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def criticalRatio (s:ℝ)(z:ℂ):ℂ:=ratioC s ((abscissa s 0:ℂ)+z/2)
def secondGerm (f:ℂ→ℂ):ℂ→ℂ:=dslope (dslope f 0) 0
lemma second_decompose (f:ℂ→ℂ)(z:ℂ):f z=f 0+z*deriv f 0+z^2*secondGerm f z:=by
  have A:=sub_smul_dslope f 0 z;have B:=sub_smul_dslope (dslope f 0) 0 z
  simp only[sub_zero,smul_eq_mul,dslope_same] at A B
  unfold secondGerm;linear_combination -A-z*B
lemma gamma_pos_analytic {z:ℂ}(X:0<z.re):AnalyticAt ℂ Complex.Gamma z:=by
  have I:AnalyticAt ℂ (fun w:ℂ=>(Complex.Gamma w)⁻¹) z:=(Complex.analyticOnNhd_univ_iff_differentiable.mpr Complex.differentiable_one_div_Gamma) z (mem_univ _)
  have K:=I.inv (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos X))
  have E:(fun w:ℂ=>(Complex.Gamma w)⁻¹)⁻¹=Complex.Gamma:=by ext w;change ((Complex.Gamma w)⁻¹)⁻¹=_;rw[inv_inv]
  rwa[E] at K
lemma cr_analytic {s:ℝ}{z:ℂ}(S:0<s)(A:0<((abscissa s 0:ℂ)+z/2).re):AnalyticAt ℂ (criticalRatio s) z:=by
  let w:=fun u:ℂ=>(abscissa s 0:ℂ)+u/2
  have W:AnalyticAt ℂ w z:=by unfold w;fun_prop
  have B:0<(w z+(s:ℂ)).re:=by change 0<(_+(s:ℂ)).re;rw[Complex.add_re,Complex.ofReal_re];linarith
  exact ((gamma_pos_analytic B).comp (x:=z) (f:=fun u:ℂ=>w u+(s:ℂ)) (W.add analyticAt_const)).div
    ((gamma_pos_analytic A).comp (x:=z) (f:=w) W) (Complex.Gamma_ne_zero_of_re_pos A)
lemma cr_origin {s:ℝ}(S:0<s)(U:s<1):AnalyticAt ℂ (criticalRatio s) 0:=cr_analytic S (by simp [abscissa];linarith)
lemma cr_vert (s ξ γ:ℝ):criticalRatio s (vertical γ ξ)=ratioC s (shiftedPoint s ξ γ):=by
  unfold criticalRatio vertical shiftedPoint abscissa;congr 1;push_cast;ring
lemma conjugate_shift (s ξ γ:ℝ):shiftedPoint s (-ξ) γ=conj (shiftedPoint s ξ γ):=by
  unfold shiftedPoint;push_cast;simp only[map_add,map_div₀,map_ofNat,map_mul,Complex.conj_I,Complex.conj_ofReal];ring
lemma euclid_cr_pair (s ξ γ:ℝ):euclidRobin s ξ γ=mixedPref s*(criticalRatio s (vertical γ ξ)*criticalRatio s (vertical γ (-ξ))).re:=by
  rw[cr_vert,cr_vert,conjugate_shift,ratioC_conj,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,euclidRobin]
lemma critical_cr_pair (s:ℝ):criticalRobin s=mixedPref s*((criticalRatio s 0)^2).re:=by
  have E:=euclid_cr_pair s 0 0;simpa only[euclid_edge,criticalRobin,vertical,Complex.ofReal_zero,neg_zero,mul_zero,add_zero,pow_two] using E

def scaledDir (m:ℝ)(d:ℂ)(t:ℝ):ℂ:=(m:ℂ)*(t:ℂ)+d
def curvedArg (m:ℝ)(d:ℂ)(t:ℝ):ℂ:=(t:ℂ)*scaledDir m d t
def curveRem (f:ℂ→ℂ)(m:ℝ)(d:ℂ)(t:ℝ):ℂ:=(scaledDir m d t)^2*secondGerm f (curvedArg m d t)
def curveFactor (f:ℂ→ℂ)(m:ℝ)(d:ℂ)(t:ℝ):ℂ:=scaledDir m d t*deriv f 0+(t:ℂ)*curveRem f m d t
def parabolaCoeff (f:ℂ→ℂ)(m t:ℝ):ℂ:=
  f 0*(2*(m:ℂ)*deriv f 0+curveRem f m I t+curveRem f m (-I) t)+curveFactor f m I t*curveFactor f m (-I) t

lemma parabola_exact (f:ℂ→ℂ)(m t:ℝ):
  f (vertical (m*t^2) t)*f (vertical (m*t^2) (-t))-f 0^2=(t:ℂ)^2*parabolaCoeff f m t:=by
  have A:vertical (m*t^2) t=curvedArg m I t:=by unfold vertical curvedArg scaledDir;push_cast;ring
  have B:vertical (m*t^2) (-t)=curvedArg m (-I) t:=by unfold vertical curvedArg scaledDir;push_cast;ring
  rw[A,B,second_decompose f (curvedArg m I t),second_decompose f (curvedArg m (-I) t)]
  unfold parabolaCoeff curveFactor curveRem;generalize secondGerm f (curvedArg m I t)=p;generalize secondGerm f (curvedArg m (-I) t)=q
  unfold curvedArg scaledDir;ring
lemma parabola_cont {f:ℂ→ℂ}(A:AnalyticAt ℂ f 0)(m:ℝ):ContinuousAt (parabolaCoeff f m) 0:=by
  have G:ContinuousAt (secondGerm f) 0:=((A.dslope 0).dslope 0).continuousAt
  have H(d:ℂ):ContinuousAt (fun t=>secondGerm f (curvedArg m d t)) 0:=by
    have W:Continuous (curvedArg m d):=by unfold curvedArg scaledDir;fun_prop
    have X:curvedArg m d 0=0:=by simp [curvedArg]
    exact (X ▸ G).comp (f:=curvedArg m d) W.continuousAt
  have D(d:ℂ):Continuous (scaledDir m d):=by unfold scaledDir;fun_prop
  have R(d:ℂ):ContinuousAt (curveRem f m d) 0:=((D d).continuousAt.pow 2).mul (H d)
  have F(d:ℂ):ContinuousAt (curveFactor f m d) 0:=((D d).continuousAt.mul continuousAt_const).add (Complex.continuous_ofReal.continuousAt.mul (R d))
  exact (continuousAt_const.mul ((continuousAt_const.add (R I)).add (R (-I)))).add ((F I).mul (F (-I)))
lemma parabola_origin (f:ℂ→ℂ)(m:ℝ):parabolaCoeff f m 0=2*(m:ℂ)*f 0*deriv f 0+(deriv f 0)^2-2*f 0*secondGerm f 0:=by
  unfold parabolaCoeff curveFactor curveRem curvedArg scaledDir;simp only[Complex.ofReal_zero,mul_zero,zero_mul,zero_add,add_zero,neg_sq,Complex.I_sq];linear_combination -(deriv f 0)^2*Complex.I_sq

def staticBend (s:ℝ):ℝ:=mixedPref s*((deriv (criticalRatio s) 0)^2-2*criticalRatio s 0*secondGerm (criticalRatio s) 0).re

lemma euclid_cr_deriv {s γ xi:ℝ}(S:0<s)(A:0<abscissa s γ):
    HasDerivAt (euclidRobin s xi) (mixedPref s*(deriv (criticalRatio s) (vertical γ xi)*criticalRatio s (vertical γ (-xi))+
      criticalRatio s (vertical γ xi)*deriv (criticalRatio s) (vertical γ (-xi))).re) γ:=by
  have D(k:ℝ):HasDerivAt (fun t:ℝ=>criticalRatio s (vertical t k)) (deriv (criticalRatio s) (vertical γ k)) γ:=by
    have Q:0<((abscissa s 0:ℂ)+vertical γ k/2).re:=by
      rw[Complex.add_re,Complex.ofReal_re,show (vertical γ k/2).re=γ/2 by simp [Complex.div_re,vertical_re]];unfold abscissa at *;linarith
    have F:= (cr_analytic S Q).differentiableAt.hasDerivAt
    have K:HasDerivAt (fun w:ℂ=>w+I*(k:ℂ)) 1 (γ:ℂ):=by simpa only[id_eq] using (hasDerivAt_id (γ:ℂ)).add_const (I*(k:ℂ))
    have V:HasDerivAt (fun w:ℂ=>criticalRatio s (w+I*(k:ℂ))) (deriv (criticalRatio s) (vertical γ k)) (γ:ℂ):=by
      simpa only[Function.comp_def,mul_one] using (show HasDerivAt (criticalRatio s) (deriv (criticalRatio s) (vertical γ k)) ((γ:ℂ)+I*(k:ℂ)) from F).comp (γ:ℂ) K
    exact V.comp_ofReal
  have P:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt γ ((D xi).fun_mul (D (-xi)))
  have E:euclidRobin s xi=fun t=>mixedPref s*(criticalRatio s (vertical t xi)*criticalRatio s (vertical t (-xi))).re:=funext fun t=>euclid_cr_pair s xi t
  rw[E];exact P.const_mul (mixedPref s)

lemma cr_velocity {s:ℝ}(S:0<s)(U:s<1):mixedPref s*(2*criticalRatio s 0*deriv (criticalRatio s) 0).re= -horizonSlope s 0 0:=by
  have D:=euclid_cr_deriv (γ:=0) (xi:=0) S (by unfold abscissa;linarith)
  have H:=D.unique (euclid_onset S U 0)
  simp only[vertical,Complex.ofReal_zero,mul_zero,add_zero,neg_zero] at H
  convert H using 2;ring

/-- True parabolic frequency expansion, including its horizon-determined
time derivative and an independently fixed spatial curvature. -/
theorem parabolic_transfer {s:ℝ}(S:0<s)(U:s<1)(m:ℝ):
    Tendsto (fun t:ℝ=>(euclidRobin s t (m*t^2)-criticalRobin s)/t^2) (𝓝[≠]0)
      (𝓝 (staticBend s-m*horizonSlope s 0 0)):=by
  let f:=criticalRatio s
  have C:ContinuousAt (fun t:ℝ=>mixedPref s*(parabolaCoeff f m t).re) 0:=continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (f:=parabolaCoeff f m) (parabola_cont (f:=f) (cr_origin S U) m))
  have V:mixedPref s*(parabolaCoeff f m 0).re=staticBend s-m*horizonSlope s 0 0:=by
    rw[parabola_origin,show 2*(m:ℂ)*f 0*deriv f 0+(deriv f 0)^2-2*f 0*secondGerm f 0=(m:ℂ)*(2*f 0*deriv f 0)+((deriv f 0)^2-2*f 0*secondGerm f 0) by ring,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change _=mixedPref s*((deriv f 0)^2-2*f 0*secondGerm f 0).re-m*horizonSlope s 0 0
    have B:mixedPref s*(2*f 0*deriv f 0).re= -horizonSlope s 0 0:=cr_velocity S U
    linear_combination m*B
  rw[←V];apply (C.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht;have T:t≠0:=ht
  have H:=congrArg Complex.re (parabola_exact f m t)
  have RM(x:ℝ)(z:ℂ):((x:ℂ)*z).re=x*z.re:=by simp [Complex.mul_re]
  rw[Complex.sub_re,←Complex.ofReal_pow,RM] at H
  rw[euclid_cr_pair,critical_cr_pair];change mixedPref s*(parabolaCoeff f m t).re=(mixedPref s*(f _*f _).re-mixedPref s*(f 0^2).re)/t^2;field_simp[T];linear_combination -(mixedPref s)*H

#print axioms parabolic_transfer
end
end AdS4CFT3.Scalar.Thermal
