import AdS4CFT3.D4FluxActualSphericalThreeFormCurl

/-! # Actual three-form mode in the first-order Freund–Rubin angular operator

The ambient expression i_x *₈ d for the curl is itself a genuine
linear polynomial operator in the actual exterior-form realization.
For each self/anti-selfdual closed-coclosed ambient 4-form its
radial contraction is a true eigenvector of this operator and of
the universal shifted 11d angular mass operator (curl²+6 curl)/4.
Evaluation on the true sphere intertwines the operator rather
than merely substituting its numerical eigenvalue. No exact
polynomial angular gauge mode can have the nonzero signed curl
eigenvalue. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualThreeFormFreundRubinMass
open D4FluxAmbientFormOscillator (End exterior radial d_squared)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxActualAmbientFormEvaluation (evaluate eval_radial)
open D4FluxActualSphericalThreeFormCurl (helicity frequency field coneThree derivative nonzero_three angularCurl
  dimensionlessMass shifted_frequency)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)

def curl:End Form:=(radial actual).comp (hodge.comp (exterior actual))
theorem curl_restrict (f:Form) (n:Sphere):field (curl f) n=angularCurl f n:=by
  change evaluate (complexify n.1) (radial actual (hodge (exterior actual f)))=_
  rw [eval_radial]
  rfl
theorem eigen {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4)
    (heavy:Bool) (hs:hodge T=helicity heavy • T):
    curl (coneThree T)=frequency n heavy • coneThree T:=by
  change radial actual (hodge (exterior actual (coneThree T)))=_
  rw [derivative h,map_smul,hs,map_smul,map_smul,smul_smul,mul_comm]
  rfl
theorem frequency_ne (n:ℕ) (heavy:Bool):frequency n heavy≠0:=by
  unfold frequency
  apply mul_ne_zero
  · cases heavy <;>norm_num [helicity]
  · exact_mod_cast (show n+4≠0 by omega)
theorem gauge_exact_zero (f:Form):curl (exterior actual f)=0:=by
  change radial actual (hodge (exterior actual (exterior actual f)))=0
  rw [d_squared,map_zero,map_zero]
theorem physical_not_exact {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4) (hne:T≠0)
    (heavy:Bool) (hs:hodge T=helicity heavy • T):
    coneThree T∉LinearMap.range (exterior actual):=by
  rintro ⟨f,H⟩
  have E:=eigen h heavy hs
  rw [←H,gauge_exact_zero,H] at E
  exact nonzero_three h hne ((smul_eq_zero.mp E.symm).resolve_left (frequency_ne n heavy))

/-- Radius L=R/2 and universal +6 curl shift in the linearized
Freund–Rubin Maxwell-Chern–Simons equation, before spectral projection. -/
def massOperator:End Form:=(1/4:ℂ) • (curl.comp curl+(6:ℂ) • curl)
theorem physical_mass {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4)
    (heavy:Bool) (hs:hodge T=helicity heavy • T):
    massOperator (coneThree T)= (dimensionlessMass n heavy:ℂ) • coneThree T:=by
  have E:=eigen h heavy hs
  change (1/4:ℂ) • (curl (curl (coneThree T))+(6:ℂ) • curl (coneThree T))=_
  rw [E,map_smul,E]
  simp only [smul_smul,←add_smul]
  rw [←pow_two,shifted_frequency,show (1/4:ℂ)*(4*(dimensionlessMass n heavy:ℂ))=(dimensionlessMass n heavy:ℂ) by ring]
theorem field_mass {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4)
    (heavy:Bool) (hs:hodge T=helicity heavy • T) (x:Sphere):
    field (massOperator (coneThree T)) x=(dimensionlessMass n heavy:ℂ) • field (coneThree T) x:=by
  rw [physical_mass h heavy hs]
  exact map_smul _ _ _

/-- Each nonzero genuine mode forces the 4d separated mass equation;
a scalar amplitude cancellation cannot be inferred from a formally
zero angular representative. -/
theorem separated_mass {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4) (hne:T≠0)
    (heavy:Bool) (hs:hodge T=helicity heavy • T) (box φ:ℂ):
    box • coneThree T=φ • massOperator (coneThree T)↔box=φ*(dimensionlessMass n heavy:ℂ):=by
  rw [physical_mass h heavy hs,smul_smul]
  constructor
  · intro H
    have Q:(box-φ*(dimensionlessMass n heavy:ℂ)) • coneThree T=0:=by
      calc
        _=box • coneThree T-(φ*(dimensionlessMass n heavy:ℂ)) • coneThree T:=sub_smul _ _ _
        _=0:=by rw [H,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp Q).resolve_right (nonzero_three h hne))
  · rintro rfl;rfl
end D4FluxActualThreeFormFreundRubinMass
#print axioms AdS4CFT3.D4FluxActualThreeFormFreundRubinMass.physical_mass
#print axioms AdS4CFT3.D4FluxActualThreeFormFreundRubinMass.separated_mass
