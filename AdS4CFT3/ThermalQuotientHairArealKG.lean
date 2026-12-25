import AdS4CFT3.ThermalQuotientHairAreal
import AdS4CFT3.ThermalQuotientRicciClosure
/-! Full pullback of divergence-form KG and of regular scalar jets to the
exterior r>R; no sign or nonvanishing of the radial derivative is required. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qPull_diff2 {R r:ℝ}(A:0<R)(B:R<r){v:ℝ→ℝ}(V:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v u)(W:DifferentiableAt ℝ (deriv v) (qUAR R r)):
    DifferentiableAt ℝ (deriv (qPull R v)) r:=by
  have P:0<r:=A.trans B
  have E:deriv (qPull R v)=ᶠ[𝓝 r] fun x=>deriv v (qUAR R x)*qUDr R x:=by
    filter_upwards[Ioi_mem_nhds B] with x X using (qPull_jet (A.trans X).ne' (V _ (qUAR_mem A X)).hasDerivAt).deriv
  have D:DifferentiableAt ℝ (qUDr R) r:=((qUAR_jet R P.ne').differentiableAt.const_mul (-2)).div differentiableAt_id P.ne'
  exact ((W.comp r (qUAR_jet R P.ne').differentiableAt).mul D).congr_of_eventuallyEq E
lemma qCompFlux_d (g t:ℝ){m χ v:ℝ→ℝ}{u:ℝ}(U:0<u)(M:DifferentiableAt ℝ m u)(C:DifferentiableAt ℝ χ u)(D:DifferentiableAt ℝ (deriv v) u)(K:qAreaKG g t m χ v u=0):
    HasDerivAt (qCompFlux t m χ v) (Real.exp (-(χ u))*u^(-(5/2):ℝ)*qPotentialD g (v u)/4) u:=by
  have P:DifferentiableAt ℝ (qAreaP t) u:=(qP_jet U).differentiableAt.add ((qShapeWeight_diff U).const_mul t)
  have F:DifferentiableAt ℝ (qCompFlux t m χ v) u:=((C.neg.exp.mul (P.sub ((differentiableAt_id.const_mul (2:ℝ)).mul M))).mul D)
  unfold qAreaKG at K;change Real.exp (χ u)*deriv (qCompFlux t m χ v) u+_ - _=0 at K
  apply F.hasDerivAt.congr_deriv;rw[Real.exp_neg,qPotentialD];field_simp[Real.exp_ne_zero _];linear_combination (norm:=ring_nf) 16*K
lemma qAreal_flux_kg (g:ℝ){R r:ℝ}(A:0<R)(B:R<r)(m χ v:ℝ→ℝ)
    (V:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v u)
    (D:HasDerivAt (qCompFlux (qShapeShift R) m χ v) (Real.exp (-(χ (qUAR R r)))*(qUAR R r)^(-(5/2):ℝ)*qPotentialD g (v (qUAR R r))/4) (qUAR R r)):
    HasDerivAt (qRadFlux R m χ v) (r^2*Real.exp (-(qPull R χ r))*qPotentialD g (qPull R v r)) r:=by
  have P:=A.trans B;have U:=qUAR_mem A B
  have E:qRadFlux R m χ v=ᶠ[𝓝 r] fun x=> -2*R^3*qCompFlux (qShapeShift R) m χ v (qUAR R x):=by
    filter_upwards[Ioi_mem_nhds B] with x X using qFlux_radial A X m χ v (V _ (qUAR_mem A X))
  apply (((D.comp r (qUAR_jet R P.ne')).const_mul (-2*R^3)).congr_of_eventuallyEq E).congr_deriv
  rw[(qRadialFactors U.1).2.1,qUAR_sqrt A B];unfold qUDr qPull qUAR;field_simp[A.ne',P.ne'] <;> ring
lemma qArealFlux_residual (g:ℝ){R r:ℝ}(P:r≠0)(m χ v:ℝ→ℝ){b c w:ℝ}
    (F:HasDerivAt (qPhysB R m) b r)(C:HasDerivAt (qPull R χ) c r)(V:HasDerivAt (deriv (qPull R v)) w r)
    (D:HasDerivAt (qRadFlux R m χ v) (r^2*Real.exp (-(qPull R χ r))*qPotentialD g (qPull R v r)) r):
    qArealKGValue r (qPhysB R m r) b c (deriv (qPull R v) r) w (qPotentialD g (qPull R v r))=0:=by
  let e:=Real.exp (-(qPull R χ r));let f:=qPhysB R m r;let z:=deriv (qPull R v) r;let vp:=qPotentialD g (qPull R v r)
  have J:=((((hasDerivAt_id' r).fun_pow 2).fun_mul C.neg.exp).fun_mul F).fun_mul V
  have K:=J.unique D
  have G:e*(z*(f*(2*r-c*r^2)+b*r^2)+f*w*r^2)=e*(r^2*vp):=by
    simp only[Pi.neg_apply] at K
    change _=r^2*e*vp at K
    norm_num at K
    linear_combination K
  have W:=mul_left_cancel₀ (show e≠0 from Real.exp_ne_zero _) G
  change qArealKGValue r f b c z w vp=0
  calc _=((z*(f*(2*r-c*r^2)+b*r^2)+f*w*r^2)-r^2*vp)/r^2:=by unfold qArealKGValue;field_simp[P] <;> ring
       _=0:=by rw[W];ring
#print axioms qAreal_flux_kg
#print axioms qArealFlux_residual
end
end AdS4CFT3.Scalar.Thermal
