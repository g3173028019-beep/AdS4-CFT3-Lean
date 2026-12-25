import AdS4CFT3.ThermalRobinRelaxation
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! The critical relaxation coefficient in physical special functions.
Both the temporal slope and the spatial curvature are derived by
differentiating the same normalized Gamma ratio, not by inserting them
as coefficients of an effective Taylor ansatz. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

lemma second_germ_deriv {f:ℂ→ℂ}(A:AnalyticAt ℂ f 0):2*secondGerm f 0=deriv (deriv f) 0:=by
  let p:=FormalMultilinearSeries.ofScalars ℂ (fun n=>iteratedDeriv n f 0/n.factorial)
  have H:HasFPowerSeriesAt f p 0:=A.hasFPowerSeriesAt
  have E:p.fslope.fslope.coeff 0=secondGerm f 0:=H.dslope_fslope.dslope_fslope.coeff_zero 1
  rw[FormalMultilinearSeries.coeff_fslope,FormalMultilinearSeries.coeff_fslope] at E
  unfold p at E;rw[FormalMultilinearSeries.coeff_ofScalars] at E
  norm_num [iteratedDeriv_succ] at E
  linear_combination -2*E

def gammaAnchor (s:ℝ)(w:ℂ):ℂ:=(abscissa s 0:ℂ)+w/2
lemma anchor_jet (s:ℝ)(w:ℂ):HasDerivAt (gammaAnchor s) (1/2:ℂ) w:=by
  change HasDerivAt (fun t:ℂ=>(abscissa s 0:ℂ)+t/2) (1/2:ℂ) w
  apply HasDerivAt.const_add
  exact (hasDerivAt_id w).div_const (2:ℂ)
lemma right_nat_avoid {z:ℂ}(X:0<z.re)(n:ℕ):z≠ -(n:ℂ):=by intro E;rw[E] at X;simp at X;linarith
lemma dg_analytic {z:ℂ}(Z:0<z.re):AnalyticAt ℂ Complex.digamma z:=(gamma_pos_analytic Z).deriv.div (gamma_pos_analytic Z) (Complex.Gamma_ne_zero_of_re_pos Z)
lemma cr_logderiv {s:ℝ}{z:ℂ}(S:0<s)(X:0<(gammaAnchor s z).re):
    logDeriv (criticalRatio s) z=(Complex.digamma (gammaAnchor s z+(s:ℂ))-Complex.digamma (gammaAnchor s z))/2:=by
  let a:=gammaAnchor s;have A:=anchor_jet s z
  have B:HasDerivAt (fun t:ℂ=>a t+(s:ℂ)) (1/2:ℂ) z:=A.add_const _
  have Y:0<(a z+(s:ℂ)).re:=by rw[Complex.add_re,Complex.ofReal_re];linarith
  have F:=A.logDeriv_Gamma (right_nat_avoid X);have G:=B.logDeriv_Gamma (right_nat_avoid Y)
  change logDeriv (fun t:ℂ=>Complex.Gamma (a t+(s:ℂ))/Complex.Gamma (a t)) z=_
  rw[logDeriv_fun_div (f:=fun t:ℂ=>Complex.Gamma (a t+(s:ℂ))) (g:=fun t:ℂ=>Complex.Gamma (a t)) z (Complex.Gamma_ne_zero_of_re_pos Y) (Complex.Gamma_ne_zero_of_re_pos X)
    ((gamma_pos_analytic Y).differentiableAt.comp z B.differentiableAt) ((gamma_pos_analytic X).differentiableAt.comp z A.differentiableAt),G,F];ring

set_option maxHeartbeats 800000 in
lemma cr_logderiv_jet {s:ℝ}(S:0<s)(U:s<1):
    HasDerivAt (logDeriv (criticalRatio s))
      ((deriv Complex.digamma (gammaAnchor s 0+(s:ℂ))-deriv Complex.digamma (gammaAnchor s 0))/4) 0:=by
  let a:=gammaAnchor s;have X:0<(a 0).re:=by simp [a,gammaAnchor,abscissa];linarith
  have Y:0<(a 0+(s:ℂ)).re:=by rw[Complex.add_re,Complex.ofReal_re];linarith
  have A:=anchor_jet s 0;have B:=A.add_const (s:ℂ)
  have P:HasDerivAt (fun t:ℂ=>Complex.digamma (a t+(s:ℂ))) (deriv Complex.digamma (a 0+(s:ℂ))*(1/2)) 0:=((dg_analytic Y).differentiableAt.hasDerivAt).comp 0 B
  have Q:HasDerivAt (fun t:ℂ=>Complex.digamma (a t)) (deriv Complex.digamma (a 0)*(1/2)) 0:=((dg_analytic X).differentiableAt.hasDerivAt).comp 0 A
  have V:∀ᶠ z in 𝓝 (0:ℂ),0<(a z).re:=(Complex.continuous_re.continuousAt.comp (f:=a) A.continuousAt).tendsto.eventually_const_lt X
  have F:logDeriv (criticalRatio s) =ᶠ[𝓝 (0:ℂ)] (fun t=>(Complex.digamma (a t+(s:ℂ))-Complex.digamma (a t))/2):=V.mono fun _ h=>cr_logderiv S h
  have VJ:HasDerivAt (fun t=>(Complex.digamma (a t+(s:ℂ))-Complex.digamma (a t))/2) ((deriv Complex.digamma (a 0+(s:ℂ))*(1/2)-deriv Complex.digamma (a 0)*(1/2))/2) 0:=(P.sub Q).div_const _
  apply (VJ.congr_of_eventuallyEq F).congr_deriv;ring

def psiGap (s:ℝ):ℝ:=(Complex.digamma (gammaAnchor s 0+(s:ℂ))-Complex.digamma (gammaAnchor s 0)).re
def triGap (s:ℝ):ℝ:=(deriv Complex.digamma (gammaAnchor s 0)-deriv Complex.digamma (gammaAnchor s 0+(s:ℂ))).re
lemma cr_real (s:ℝ):criticalRatio s 0=(ratioR s (abscissa s 0):ℂ):=by rw[criticalRatio,zero_div,add_zero,ratio_at_real]
lemma abs_digamma {s:ℝ}(S:0<s)(U:s<1):horizonSlope s 0 0= -criticalRobin s*psiGap s:=by
  let a:=gammaAnchor s 0;let r:=ratioR s (abscissa s 0);let d:=Complex.digamma (a+(s:ℂ))-Complex.digamma a
  have X:0<(gammaAnchor s 0).re:=by simp [gammaAnchor,abscissa];linarith
  have R:0<r:=ratioR_pos S (by unfold abscissa;linarith)
  have P:=cr_logderiv S X;rw[logDeriv_apply,cr_real] at P;change deriv (criticalRatio s) 0/(r:ℂ)=d/2 at P
  have F:deriv (criticalRatio s) 0=(r:ℂ)*d/2:=by field_simp [(Complex.ofReal_ne_zero.mpr R.ne')] at P ⊢;linear_combination P
  have V:=cr_velocity S U;rw[F,cr_real] at V
  change mixedPref s*(2*(r:ℂ)*((r:ℂ)*d/2)).re= -horizonSlope s 0 0 at V
  rw[show 2*(r:ℂ)*((r:ℂ)*d/2)=((r^2:ℝ):ℂ)*d by push_cast;ring,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at V
  change _= -(mixedPref s*r^2)*d.re;linarith only [V]
lemma bend_trigamma {s:ℝ}(S:0<s)(U:s<1):staticBend s=criticalRobin s*triGap s/4:=by
  let f:=criticalRatio s;let r:=ratioR s (abscissa s 0);let a:=gammaAnchor s 0
  let d:=deriv Complex.digamma (a+(s:ℂ))-deriv Complex.digamma a
  have A:AnalyticAt ℂ f 0:=cr_origin S U
  have P:0<r:=ratioR_pos S (by unfold abscissa;linarith)
  have R:f 0=(r:ℂ):=cr_real s
  have N:f 0≠0:=R ▸ Complex.ofReal_ne_zero.mpr P.ne'
  have L:HasDerivAt (logDeriv f) ((deriv (deriv f) 0*f 0-deriv f 0*deriv f 0)/(f 0)^2) 0:=
    A.deriv.differentiableAt.hasDerivAt.div A.differentiableAt.hasDerivAt N
  have Q: (deriv (deriv f) 0*f 0-deriv f 0*deriv f 0)/(f 0)^2=d/4:=L.unique (cr_logderiv_jet S U)
  have K:(deriv f 0)^2-2*f 0*secondGerm f 0= -((r^2/4:ℝ):ℂ)*d:=by
    rw[←second_germ_deriv A,R] at Q;rw[R];push_cast;field_simp [Complex.ofReal_ne_zero.mpr P.ne'] at Q ⊢;linear_combination -Q
  change mixedPref s*((deriv f 0)^2-2*f 0*secondGerm f 0).re=_
  rw[K,neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have H:triGap s= -d.re:=by unfold triGap d a;simp only[Complex.sub_re];ring
  rw[H];change _=mixedPref s*r^2*(-d.re)/4;ring

/-- The dimensionless critical relaxation coefficient, fully in digamma
and trigamma data at x=(1−s)/2 and x+s=(1+s)/2. -/
theorem relaxation_polygamma {s:ℝ}(S:0<s)(U:s<1):relaxD s=triGap s/(4*psiGap s):=by
  have N:psiGap s≠0:=by intro E;have R:=horizonSlope_pos S U 0 0;rw[abs_digamma S U,E,mul_zero] at R;exact lt_irrefl _ R
  rw[relaxD,bend_trigamma S U,abs_digamma S U];field_simp[(critical_neg S U).ne,N] <;> ring

#print axioms relaxation_polygamma
end
end AdS4CFT3.Scalar.Thermal
