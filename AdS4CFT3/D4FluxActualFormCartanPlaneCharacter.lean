import AdS4CFT3.D4FluxActualFormCartanPlanePullback
import AdS4CFT3.D4FluxActualFormCartanProjection
import AdS4CFT3.D4FluxActualScalarChargeCubicDictionary

/-! # Exact full geometric form Cartan condition and genuine differential covariance

The proven actual plane pullback acts by the exact
four-vector basis character. Equality with the
specified exponential for every real angle in
each plane is therefore equivalent to the original
simultaneous real-generator eigenconditions.
The actual form pullback commutes with every map
intertwining the four generators, including exterior,
codifferential, radial contraction, and Laplace.
This identifies the full-weight polynomial form
spaces in the rank proof with the actual continuous
round-sphere geometric rotation characters.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanPlaneCharacter
open D4FluxActualFormCartanPlanePullback (planeFormPullback actual_form_plane_basis)
open D4FluxActualFormCartanBasis (formPlaneWeight formWeightVector true_form_basis_Cartan)
open D4FluxActualFormCartanGenerator
  (formCartan formCartan_mem true_form_cartan_map plane_d plane_c plane_radial plane_wedge plane_lap)
open D4FluxActualFormCartanProjection (true_Cartan_support plane_generator_coeff)
open D4FluxActualScalarChargeCubicDictionary (phase_distinguishes)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualNullFormGradedShell (Index diagCoeff)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualFormCartanGenerator (planeGenerator)
open D4FluxAmbientFormOscillator (End exterior codiff radial wedgeRadial lap)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem actual_form_plane_coeff (a:Fin 4) (t:ℝ) (T:Form) (i:Index):
    nullTensorBasis.repr (planeFormPullback a t T) i=
      phase (formPlaneWeight a i.1 i.2) t*nullTensorBasis.repr T i:=
  diagCoeff _ _ (fun j=>actual_form_plane_basis a t j.1 j.2) T i

theorem geometric_form_character {q:Fin 4→ℤ} {T:Form} (H:T∈formCartan q) (a:Fin 4) (t:ℝ):
    planeFormPullback a t T=phase (q a) t • T:=by
  apply nullTensorBasis.repr.injective
  ext i
  rw [actual_form_plane_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul]
  by_cases E:nullTensorBasis.repr T i=0
  · simp [E]
  · have Q:=congrFun (true_Cartan_support H E) a
    rw [show formPlaneWeight a i.1 i.2=q a from Q]

theorem genuine_full_form_Cartan_iff (q:Fin 4→ℤ) (T:Form):
    T∈formCartan q↔∀a:Fin 4,∀t:ℝ,planeFormPullback a t T=phase (q a) t • T:=by
  constructor
  · exact geometric_form_character
  · intro H
    apply (formCartan_mem _ _).mpr
    intro a
    apply nullTensorBasis.repr.injective
    ext i
    rw [plane_generator_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul]
    by_cases N:nullTensorBasis.repr T i=0
    · simp [N]
    · have E:formPlaneWeight a i.1 i.2=q a:=by
        apply phase_distinguishes
        intro t
        have W:=congrArg (fun z:Form=>nullTensorBasis.repr z i) (H a t)
        rw [actual_form_plane_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul] at W
        exact mul_right_cancel₀ N W
      rw [E]

theorem true_form_plane_commute (a:Fin 4) (t:ℝ) (L:End Form)
    (H:∀b:Fin 4,∀T:Form,planeGenerator b (L T)=L (planeGenerator b T)) (T:Form):
    planeFormPullback a t (L T)=L (planeFormPullback a t T):=by
  have E:(planeFormPullback a t).comp L=L.comp (planeFormPullback a t):=by
    apply nullTensorBasis.ext
    intro i
    simp only [LinearMap.comp_apply]
    rw [actual_form_plane_basis]
    have Q:=true_form_cartan_map H (true_form_basis_Cartan i.1 i.2)
    rw [geometric_form_character Q a t,map_smul]
    rfl
  exact DFunLike.congr_fun E T

theorem actual_plane_form_d (a:Fin 4) (t:ℝ) (T:Form):
    planeFormPullback a t (exterior actual T)=exterior actual (planeFormPullback a t T):=
  true_form_plane_commute a t _ plane_d T
theorem actual_plane_form_c (a:Fin 4) (t:ℝ) (T:Form):
    planeFormPullback a t (codiff actual T)=codiff actual (planeFormPullback a t T):=
  true_form_plane_commute a t _ plane_c T
theorem actual_plane_form_radial (a:Fin 4) (t:ℝ) (T:Form):
    planeFormPullback a t (radial actual T)=radial actual (planeFormPullback a t T):=
  true_form_plane_commute a t _ plane_radial T
theorem actual_plane_form_lap (a:Fin 4) (t:ℝ) (T:Form):
    planeFormPullback a t (lap actual T)=lap actual (planeFormPullback a t T):=
  true_form_plane_commute a t _ plane_lap T

end D4FluxActualFormCartanPlaneCharacter
#print axioms AdS4CFT3.D4FluxActualFormCartanPlaneCharacter.genuine_full_form_Cartan_iff
#print axioms AdS4CFT3.D4FluxActualFormCartanPlaneCharacter.true_form_plane_commute
