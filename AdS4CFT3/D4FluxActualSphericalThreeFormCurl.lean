import AdS4CFT3.D4FluxActualAmbientFormEvaluation

/-! # Genuine spherical three-form curl modes from ambient selfdual harmonics

Let T be an actual homogeneous ambient four-form polynomial whose
exterior derivative and codifferential vanish and whose ambient
Hodge star is ±T. Its radial contraction Y=i_x T is a genuine
degree-(n+1) tangential harmonic coclosed three-form, with true
dY=(n+4)T from the checked Cartan formula. Restriction to the
real sphere does not lose a nonzero mode by homogeneous polynomial
injectivity. In the oriented orthonormal split R⁸=Rn⊕T S⁷ the
usual induced Hodge operation on a tangential four-form γ is
*_7γ=i_n *_8γ; the radial part dr∧β is killed by this expression.
Applying this true ambient-Hodge/normal-contraction operation to
the ambient exterior derivative gives the signed spherical curl
±(n+4). The standard local Freund–Rubin shift then gives the
two pseudoscalar mass towers without taking their angular
frequencies as input. This construction of actual eigenmodes
does not itself assert completeness of arbitrary nonpolynomial
three-forms. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSphericalThreeFormCurl
open D4FluxAmbientFormOscillator (radial exterior euler r_squared)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic closedCoclosed tangent_mem closed_mem
  radial_mem exterior_radial coclosed_of_tangent)
open D4FluxActualAmbientExteriorForms (Form A actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxActualAmbientFormEvaluation (evaluate normal eval_radial eval_hodge restriction_injective)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)

def field (f:Form):Sphere→A:=fun n=>evaluate (complexify n.1) f
def angularCurl (f:Form) (n:Sphere):A:=
  normal (complexify n.1) (evaluate (complexify n.1) (hodge (exterior actual f)))
def coneThree (T:Form):Form:=radial actual T
def helicity (heavy:Bool):ℂ:=if heavy then 1 else -1
def frequency (n:ℕ) (heavy:Bool):ℂ:=helicity heavy*((n:ℂ)+4)
theorem weight_ne (n:ℕ):((n:ℂ)+4)≠0:=by
  exact_mod_cast (show n+4≠0 by omega)

theorem true_three {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4):
    coneThree T∈tangentHarmonic actual ((n+1:ℕ):ℂ) 3:=by
  have H:T∈closedCoclosed actual ((n:ℂ)+1-1) (3+1):=by simpa [show (3:ℂ)+1=4 by norm_num] using h
  have Q:=radial_mem actual H
  change radial actual T∈_
  simpa using Q

theorem derivative {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4):
    exterior actual (coneThree T)=((n:ℂ)+4) • T:=by
  have H:T∈closedCoclosed actual ((n:ℂ)+1-1) (3+1):=by simpa [show (3:ℂ)+1=4 by norm_num] using h
  have E:=exterior_radial actual H
  change exterior actual (radial actual T)=_
  rw [E]
  congr 1
  ring

theorem tangent_on_sphere (T:Form) (n:Sphere):
    normal (complexify n.1) (field (coneThree T) n)=0:=by
  rw [field,coneThree,←eval_radial,r_squared,map_zero]

theorem coclosed_ambient {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4):
    D4FluxAmbientFormOscillator.codiff actual (coneThree T)=0:=
  coclosed_of_tangent actual (true_three h)

theorem nonzero_three {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4) (hne:T≠0):
    coneThree T≠0:=by
  intro H
  have E:=derivative h
  rw [H,map_zero] at E
  exact hne ((smul_eq_zero.mp E.symm).resolve_left (weight_ne n))

theorem field_nonzero {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4) (hne:T≠0):
    field (coneThree T)≠0:=by
  intro F
  apply nonzero_three h hne
  apply restriction_injective (n+1) ((tangent_mem actual _ _ _).mp (true_three h)).1.1.1
    (by rw [map_zero,smul_zero])
  intro s
  have E:=congrFun F s
  simpa only [field,map_zero,Pi.zero_apply] using E

theorem actual_curl {n:ℕ} {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 4) (heavy:Bool)
    (hs:hodge T=helicity heavy • T) (x:Sphere):
    angularCurl (coneThree T) x=frequency n heavy • field (coneThree T) x:=by
  rw [angularCurl,derivative h,map_smul,hs,map_smul,map_smul,map_smul,map_smul,
    field,coneThree,eval_radial,frequency,smul_smul,mul_comm]

def dimensionlessMass (p:ℕ) (heavy:Bool):ℝ:=
  if heavy then ((p:ℝ)+4)*(p+10)/4 else ((p:ℝ)+4)*(p-2)/4
/-- The universal linearized eleven-dimensional CS shift is +6 curl
in radius-one angular units, with L=R/2. -/
theorem shifted_frequency (p:ℕ) (heavy:Bool):
    frequency p heavy^2+6*frequency p heavy=4*(dimensionlessMass p heavy:ℂ):=by
  cases heavy <;>simp [frequency,helicity,dimensionlessMass] <;>push_cast <;>ring
end D4FluxActualSphericalThreeFormCurl
#print axioms AdS4CFT3.D4FluxActualSphericalThreeFormCurl.field_nonzero
#print axioms AdS4CFT3.D4FluxActualSphericalThreeFormCurl.actual_curl
#print axioms AdS4CFT3.D4FluxActualSphericalThreeFormCurl.shifted_frequency
