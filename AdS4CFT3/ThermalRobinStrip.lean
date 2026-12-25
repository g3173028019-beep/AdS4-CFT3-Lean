import AdS4CFT3.ThermalRobinBend

/-! A two-sided neighborhood of the static threshold in which the
continued radial transfer is regular, locally strictly decreasing with
imaginary frequency, and a mixed-boundary solution has a true simple
retarded pole (including on the decaying side). -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def parSlope (s:ℝ)(p:ℝ×ℝ):ℝ:=mixedPref s*(deriv (criticalRatio s) (vertical p.2 p.1)*criticalRatio s (vertical p.2 (-p.1))+
  criticalRatio s (vertical p.2 p.1)*deriv (criticalRatio s) (vertical p.2 (-p.1))).re
lemma parSlope_cont {s:ℝ}(S:0<s)(U:s<1):ContinuousAt (parSlope s) (0,0):=by
  let v:=fun p:ℝ×ℝ=>vertical p.2 p.1;let w:=fun p:ℝ×ℝ=>vertical p.2 (-p.1)
  have V:Continuous v:=by unfold v vertical;fun_prop
  have W:Continuous w:=by unfold w vertical;fun_prop
  have V0:v (0,0)=0:=by simp [v,vertical]
  have W0:w (0,0)=0:=by simp [w,vertical]
  have A:=cr_origin S U;have B:=A.deriv
  have F:ContinuousAt (fun p=>criticalRatio s (v p)) (0,0):=(V0 ▸ A.continuousAt).comp (f:=v) V.continuousAt
  have G:ContinuousAt (fun p=>criticalRatio s (w p)) (0,0):=(W0 ▸ A.continuousAt).comp (f:=w) W.continuousAt
  have D:ContinuousAt (fun p=>deriv (criticalRatio s) (v p)) (0,0):=(V0 ▸ B.continuousAt).comp (f:=v) V.continuousAt
  have E:ContinuousAt (fun p=>deriv (criticalRatio s) (w p)) (0,0):=(W0 ▸ B.continuousAt).comp (f:=w) W.continuousAt
  exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (f:=fun p=>deriv (criticalRatio s) (v p)*criticalRatio s (w p)+criticalRatio s (v p)*deriv (criticalRatio s) (w p)) ((D.mul G).add (F.mul E)))
lemma local_thermal_box {s:ℝ}(S:0<s)(U:s<1):∃e:ℝ,0<e ∧ ∀k g:ℝ,|k|<e→|g|<e→
    0<abscissa s g ∧ -1<g ∧ deriv (euclidRobin s k) g<0:=by
  have X:0<abscissa s 0:=by unfold abscissa;linarith
  have Z:parSlope s (0,0)= -horizonSlope s 0 0:=(euclid_cr_deriv (xi:=0) S X).unique (euclid_onset S U 0)
  have V:∀ᶠ p:ℝ×ℝ in 𝓝 (0,0),parSlope s p<0:=(parSlope_cont S U).tendsto.eventually_lt_const (Z ▸ neg_neg_of_pos (horizonSlope_pos S U 0 0))
  have Q:Continuous (fun p:ℝ×ℝ=>abscissa s p.2):=by unfold abscissa;fun_prop
  have A:∀ᶠ p:ℝ×ℝ in 𝓝 (0,0),0<abscissa s p.2:=Q.continuousAt.tendsto.eventually_const_lt X
  have B:∀ᶠ p:ℝ×ℝ in 𝓝 (0,0),-1<p.2:=continuous_snd.continuousAt.tendsto.eventually_const_lt (by norm_num)
  obtain ⟨e,P,G⟩:=Metric.mem_nhds_iff.mp ((A.and B).and V)
  refine ⟨e,P,?_⟩;intro k g K J
  have H:(k,g)∈Metric.ball (0,0) e:=by simpa only[Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using And.intro K J
  obtain ⟨⟨X,Y⟩,Z⟩:=G H;refine ⟨X,Y,?_⟩;rw[(euclid_cr_deriv (γ:=g) (xi:=k) S X).deriv];exact Z

lemma lower_strip_analytic {s g:ℝ}(S:0<s)(xi:ℝ)(Y: -1<g):AnalyticAt ℂ (green s xi) (imaginaryMode g):=by
  have H(k:ℝ)(n:ℕ):imaginaryMode g≠qnm n s k:=by
    intro E;have J:=congrArg Complex.im E
    rw[imaginary_im] at J;simp [qnm,Complex.mul_im,Complex.mul_re] at J;linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact green_analytic_off (H xi) (H (-xi))
lemma euclid_from_complex_deriv {s xi g:ℝ}{d:ℂ}(A:HasDerivAt (green s xi) d (imaginaryMode g)):
    HasDerivAt (euclidRobin s xi) (d*I).re g:=by
  have D:HasDerivAt (fun w:ℂ=>I*w) I (g:ℂ):=by simpa only[id_eq,mul_one] using ((hasDerivAt_id (g:ℂ)).const_mul I)
  have G:HasDerivAt (fun w:ℂ=>green s xi (I*w)) (d*I) (g:ℂ):=(show HasDerivAt (green s xi) d (I*(g:ℂ)) from A).comp (g:ℂ) D
  have R:HasDerivAt (fun w:ℝ=>(green s xi (imaginaryMode w)).re) (d*I).re g:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ G.comp_ofReal
  have E:(fun w:ℝ=>(green s xi (imaginaryMode w)).re)=euclidRobin s xi:=funext fun w=>by rw[euclid_product,Complex.ofReal_re]
  rwa[E] at R
lemma near_pole_simple {s xi κ g:ℝ}(S:0<s)(Y: -1<g)(D:deriv (euclidRobin s xi) g≠0)(H:euclidRobin s xi g=κ):
    meromorphicOrderAt (mixedThermalGreen s κ xi) (imaginaryMode g)= -1:=by
  let c:=imaginaryMode g;let f:=fun z:ℂ=>(κ:ℂ)-green s xi z;have A:=lower_strip_analytic S xi Y
  have B:AnalyticAt ℂ f c:=analyticAt_const.sub A
  have K:f c=0:=by change (κ:ℂ)-green s xi (imaginaryMode g)=0;rw[euclid_product,H,sub_self]
  have E:deriv (green s xi) c≠0:=by
    intro Z;have Q:HasDerivAt (green s xi) 0 (imaginaryMode g):=by simpa only[←Z] using A.differentiableAt.hasDerivAt
    have V:=(euclid_from_complex_deriv Q).deriv;exact D (by simpa only[zero_mul,Complex.zero_re] using V)
  have T:HasDerivAt f (-(deriv (green s xi) c)) c:=A.differentiableAt.hasDerivAt.const_sub _
  have N:deriv f c≠0:=T.deriv ▸ neg_ne_zero.mpr E
  change meromorphicOrderAt (f⁻¹) c= -1
  rw[meromorphicOrderAt_inv,B.meromorphicOrderAt_eq,B.analyticOrderAt_eq_one_of_zero_deriv_ne_zero K N];rfl

#print axioms near_pole_simple
end
end AdS4CFT3.Scalar.Thermal
