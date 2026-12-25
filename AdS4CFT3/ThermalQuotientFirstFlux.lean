import AdS4CFT3.ThermalQuotientHairMetricJets
/-! The exact radial variational identity behind the first law.
Differentiating the mass constraint at fixed areal radius gives the
linearized mass load below. The background KG equation and lapse
constraint make the Einstein–scalar surface variation independent of r.
No variation of temperature, and no variational action, is assumed. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
def qLinearMass (γ r f z vp m w h:ℝ):ℝ:= -γ*r*z^2*m+γ*r^2*(f*z*h+vp*w)
lemma qMass_load_variation (g γ:ℝ){r b:ℝ}(P:r≠0){m φ p:ℝ→ℝ}{dm w h:ℝ}
    (M:HasDerivAt m dm b)(V:HasDerivAt φ w b)(D:HasDerivAt p h b):
    HasDerivAt (fun x=>γ*r^2*(qBlack r (m x)*p x^2/2+qPotential g (φ x)))
      (qLinearMass γ r (qBlack r (m b)) (p b) (qPotentialD g (φ b)) dm w h) b:=by
  have F:=((hasDerivAt_const b (r^2-1)).sub ((M.const_mul 2).div_const r))
  apply ((((F.fun_mul (D.fun_pow 2)).div_const 2).fun_add ((qPotential_jet g _).comp b V)).const_mul (γ*r^2)).congr_deriv
  unfold qLinearMass qBlack;dsimp;field_simp[P] <;> ring
def qKGSurface (M χ φ:ℝ→ℝ)(r:ℝ):ℝ:=Real.exp (-(χ r))*r^2*qAF M r*deriv φ r
lemma qKGSurface_jet {g γ R r:ℝ}{M χ φ:ℝ→ℝ}(A:QArealExterior g γ R M χ φ)(B:R<r):
    HasDerivAt (qKGSurface M χ φ) (Real.exp (-(χ r))*r^2*qPotentialD g (φ r)) r:=by
  have P: r≠0:=(A.radius.trans B).ne';have Z:=A.kg r B
  apply (((((A.lapse r B).neg.exp).fun_mul ((hasDerivAt_id' r).fun_pow 2)).fun_mul (qMetricF_jet A B)).fun_mul (A.scalar₂ r B).hasDerivAt).congr_deriv
  simp only[Pi.neg_apply,one_mul];change qArealKGValue r (qAF M r) (qAFP g γ M φ r) (qChiPrime γ φ r) (deriv φ r) (deriv (deriv φ) r) (qPotentialD g (φ r))=0 at Z
  unfold qArealKGValue at Z;field_simp[P] at Z;linear_combination (norm:=ring_nf) (Real.exp (-(χ r))*r)*Z
def qFirstFlux (γ:ℝ)(M χ φ dm w:ℝ→ℝ)(r:ℝ):ℝ:=Real.exp (-(χ r))*dm r-γ*qKGSurface M χ φ r*w r
lemma qFirstFlux_jet {g γ R r:ℝ}{M χ φ dm w:ℝ→ℝ}(A:QArealExterior g γ R M χ φ)(B:R<r)(W:DifferentiableAt ℝ w r)
    (D:HasDerivAt dm (qLinearMass γ r (qAF M r) (deriv φ r) (qPotentialD g (φ r)) (dm r) (w r) (deriv w r)) r):
    HasDerivAt (qFirstFlux γ M χ φ dm w) 0 r:=by
  apply ((((A.lapse r B).neg.exp).fun_mul D).fun_sub (((qKGSurface_jet A B).const_mul γ).fun_mul W.hasDerivAt)).congr_deriv
  unfold qLinearMass qKGSurface qChiPrime;simp only[Pi.neg_apply];ring
theorem first_flux_conserved {g γ R:ℝ}{M χ φ dm w:ℝ→ℝ}(A:QArealExterior g γ R M χ φ)
    (W:∀r,R<r→DifferentiableAt ℝ w r)
    (D:∀r,R<r→HasDerivAt dm (qLinearMass γ r (qAF M r) (deriv φ r) (qPotentialD g (φ r)) (dm r) (w r) (deriv w r)) r):
    ∃J:ℝ,∀r,R<r→qFirstFlux γ M χ φ dm w r=J:=by
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (isPreconnected_Ioi) (fun r B=>(qFirstFlux_jet A B (W r B) (D r B)).differentiableAt.differentiableWithinAt) (fun r B=>(qFirstFlux_jet A B (W r B) (D r B)).deriv)
#print axioms first_flux_conserved
end
end AdS4CFT3.Scalar.Thermal
