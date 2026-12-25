import AdS4CFT3.ThermalBFPolygamma
import AdS4CFT3.ThermalBFScale

/-! Direct critical response at the saturated thermal BF bound. The
parabolic scaling limit is computed from the degenerate bulk logarithmic
coefficient itself, independently of taking the open-mass relaxation limit. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def bfAnchor (z:ℂ):ℂ:=1/2+z/2
def bfRelaxCore (z:ℂ):ℂ:=Complex.digamma (bfAnchor z)
lemma bfAnchor_jet (z:ℂ):HasDerivAt bfAnchor (1/2:ℂ) z:=
  ((hasDerivAt_id' z).div_const (2:ℂ)).const_add (1/2:ℂ)
lemma bfRelaxCore_jet {z:ℂ}(P:0<(bfAnchor z).re):
    HasDerivAt bfRelaxCore (deriv Complex.digamma (bfAnchor z)/2) z:=by
  apply ((dg_analytic P).differentiableAt.hasDerivAt.comp z (bfAnchor_jet z)).congr_deriv;ring
lemma bfRelaxCore_analytic:AnalyticAt ℂ bfRelaxCore 0:=(dg_analytic (z:=bfAnchor 0) (by norm_num [bfAnchor])).comp (x:=0) (f:=bfAnchor) (by unfold bfAnchor;fun_prop)
lemma bfRelaxCore_deriv:deriv bfRelaxCore 0=((Real.pi^2/4:ℝ):ℂ):=by
  rw[(bfRelaxCore_jet (z:=0) (by norm_num [bfAnchor])).deriv,show bfAnchor 0=(1/2:ℂ) by norm_num [bfAnchor],trigamma_half];push_cast;ring
lemma bfRelaxCore_germ:(secondGerm bfRelaxCore 0).re= -7*aperyZ/4:=by
  have A:bfAnchor 0=(1/2:ℂ):=by norm_num [bfAnchor]
  have P:0<(bfAnchor 0).re:=by norm_num [bfAnchor]
  have Q:∀ᶠ z:ℂ in 𝓝 0,0<(bfAnchor z).re:=(Complex.continuous_re.continuousAt.comp (f:=bfAnchor) (bfAnchor_jet 0).continuousAt).eventually_const_lt P
  have E:deriv bfRelaxCore =ᶠ[𝓝 (0:ℂ)] fun z=>deriv Complex.digamma (bfAnchor z)/2:=Q.mono fun _ h=>(bfRelaxCore_jet h).deriv
  have J:=(((dg_analytic P).deriv.differentiableAt.hasDerivAt.comp (0:ℂ) (bfAnchor_jet 0)).div_const (2:ℂ))
  have F:=congrArg Complex.re ((second_germ_deriv bfRelaxCore_analytic).trans (J.congr_of_eventuallyEq E).deriv)
  rw[A] at F;simp only[mul_one_div,Complex.div_re,Complex.mul_re] at F;norm_num at F
  linarith only[F,tetragamma_half_re]
lemma bfEuclid_core (k g:ℝ):bfEuclid k g=(Complex.digamma 1).re-(bfRelaxCore (vertical g k)).re:=by
  have Z:bfZ k g=bfAnchor (vertical g k):=by unfold bfZ bfAnchor vertical;push_cast;ring
  rw[bfEuclid,bfRelaxCore,Z]
lemma bf_curve_exact (m t:ℝ):bfEuclid t (m*t^2)-bfEuclid 0 0=
    -t^2*(m*(Real.pi^2/4)+(curveRem bfRelaxCore m I t).re):=by
  let c:=Real.pi^2/4
  have E:vertical (m*t^2) t=curvedArg m I t:=by unfold curvedArg scaledDir vertical;push_cast;ring
  have H:bfRelaxCore (vertical (m*t^2) t)-bfRelaxCore 0=(t:ℂ)^2*((m:ℂ)*(c:ℂ)+curveRem bfRelaxCore m I t)+I*(t:ℂ)*(c:ℂ):=by
    rw[E,second_decompose bfRelaxCore (curvedArg m I t),bfRelaxCore_deriv]
    unfold curveRem curvedArg scaledDir c;push_cast;ring
  have S:=congrArg Complex.re H
  rw[←Complex.ofReal_pow] at S
  simp only[Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,sub_zero,add_zero] at S
  dsimp only[c] at S
  rw[bfEuclid_core,bfEuclid_core,show vertical 0 0=0 by simp [vertical]];linear_combination -S
lemma bf_curve_cont (m:ℝ):ContinuousAt (curveRem bfRelaxCore m I) 0:=by
  have A:ContinuousAt (secondGerm bfRelaxCore) 0:=((bfRelaxCore_analytic.dslope 0).dslope 0).continuousAt
  have Z:curvedArg m I 0=0:=by simp[curvedArg]
  have C:Continuous (curvedArg m I):=by unfold curvedArg scaledDir;fun_prop
  have D:Continuous (scaledDir m I):=by unfold scaledDir;fun_prop
  exact (D.continuousAt.pow 2).mul ((Z ▸ A).comp (f:=curvedArg m I) C.continuousAt)
lemma bf_curve_zero (m:ℝ):(curveRem bfRelaxCore m I 0).re=7*aperyZ/4:=by
  unfold curveRem curvedArg scaledDir;simp only[Complex.ofReal_zero,mul_zero,zero_mul,zero_add,Complex.I_sq,neg_one_mul,Complex.neg_re,bfRelaxCore_germ];ring
theorem bf_parabolic_scaling (m:ℝ):
    Tendsto (fun k:ℝ=>(bfEuclid k (m*k^2)-bfEuclid 0 0)/k^2) (𝓝[≠]0)
      (𝓝 (-(Real.pi^2/4)*(m+bfRelaxD))):=by
  let h:=fun t:ℝ=> -(m*(Real.pi^2/4)+(curveRem bfRelaxCore m I t).re)
  have C:ContinuousAt h 0:=(continuousAt_const.add (Complex.continuous_re.continuousAt.comp (bf_curve_cont m))).neg
  have E:h 0= -(Real.pi^2/4)*(m+bfRelaxD):=by unfold h bfRelaxD;rw[bf_curve_zero];field_simp [Real.pi_ne_zero] <;> ring
  rw[←E];apply C.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin] with t T;have N:t≠0:=T
  rw[bf_curve_exact];unfold h;field_simp[N]
#print axioms bf_parabolic_scaling
end
end AdS4CFT3.Scalar.Thermal
