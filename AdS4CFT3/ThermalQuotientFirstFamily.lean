import AdS4CFT3.ThermalQuotientFirstFlux
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! Radial surface constancy for a genuine differentiable family, not
postulated linearized Einstein perturbations: differentiate the ordinary
mass constraint in the family parameter and commute the two derivatives
by the symmetry of the actual Hessian. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
abbrev QSR:=ℝ×ℝ
def qEs:QSR:=(1,0)
def qEr:QSR:=(0,1)
def qSRPartial (v:QSR)(f:QSR→ℝ)(x:QSR):ℝ:=fderiv ℝ f x v
lemma qSlice_s {f:QSR→ℝ}{s r:ℝ}(H:DifferentiableAt ℝ f (s,r)):
    HasDerivAt (fun x=>f (x,r)) (qSRPartial qEs f (s,r)) s:=
  H.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s r))
lemma qSlice_r {f:QSR→ℝ}{s r:ℝ}(H:DifferentiableAt ℝ f (s,r)):
    HasDerivAt (fun x=>f (s,x)) (qSRPartial qEr f (s,r)) r:=
  H.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r s).prodMk (hasDerivAt_id' r))
lemma qSRPartial_jet {f:QSR→ℝ}{x:QSR}(H:ContDiffAt ℝ 2 f x)(v:QSR):
    HasFDerivAt (qSRPartial v f) ((ContinuousLinearMap.apply ℝ ℝ v) ∘L fderiv ℝ (fderiv ℝ f) x) x:=by
  have C:ContDiffAt ℝ 1 (fderiv ℝ f) x:=H.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x (C.differentiableAt one_ne_zero).hasFDerivAt
lemma qSRPartial_s_jet {f:QSR→ℝ}{s r:ℝ}(H:ContDiffAt ℝ 2 f (s,r))(v:QSR):
    HasDerivAt (fun x=>qSRPartial v f (x,r)) (fderiv ℝ (fderiv ℝ f) (s,r) qEs v) s:=by
  have G:=qSRPartial_jet H v;have C:=G.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s r));exact C
lemma qSRPartial_r_jet {f:QSR→ℝ}{s r:ℝ}(H:ContDiffAt ℝ 2 f (s,r))(v:QSR):
    HasDerivAt (fun x=>qSRPartial v f (s,x)) (fderiv ℝ (fderiv ℝ f) (s,r) qEr v) r:=by
  have G:=qSRPartial_jet H v;have C:=G.comp_hasDerivAt r ((hasDerivAt_const r s).prodMk (hasDerivAt_id' r));exact C
theorem family_first_flux {g γ R b:ℝ}{M φ:QSR→ℝ}{χ:ℝ→ℝ}
    (A:QArealExterior g γ R (fun r=>M (b,r)) χ (fun r=>φ (b,r)))
    (SM:∀r,R<r→ContDiffAt ℝ 2 M (b,r))(SP:∀r,R<r→ContDiffAt ℝ 2 φ (b,r))
    (K:∀r,R<r→∀ᶠ s:ℝ in 𝓝 b,qSRPartial qEr M (s,r)=γ*r^2*(qBlack r (M (s,r))*(qSRPartial qEr φ (s,r))^2/2+qPotential g (φ (s,r)))):
    ∃J:ℝ,∀r,R<r→qFirstFlux γ (fun x=>M (b,x)) χ (fun x=>φ (b,x))
      (fun x=>qSRPartial qEs M (b,x)) (fun x=>qSRPartial qEs φ (b,x)) r=J:=by
  apply first_flux_conserved A (fun r B=>(qSRPartial_r_jet (SP r B) qEs).differentiableAt)
  intro r B;have P: r≠0:=(A.radius.trans B).ne';have D:=SM r B;have E:=SP r B
  have M1:=qSlice_s (D.differentiableAt (by norm_num));have V:=qSlice_s (E.differentiableAt (by norm_num));have W:=qSRPartial_s_jet E qEr
  have C:=(qMass_load_variation g γ P M1 V W).congr_of_eventuallyEq (K r B)
  have H:=(qSRPartial_s_jet D qEr).unique C
  have H1:=(D.isSymmSndFDerivAt (by norm_num)).eq qEr qEs
  have H2:=(E.isSymmSndFDerivAt (by norm_num)).eq qEr qEs
  apply (qSRPartial_r_jet D qEs).congr_deriv
  rw[H1,H,(qSRPartial_r_jet E qEs).deriv,H2,(qSlice_r (E.differentiableAt (by norm_num))).deriv];rfl
#print axioms family_first_flux
end
end AdS4CFT3.Scalar.Thermal
