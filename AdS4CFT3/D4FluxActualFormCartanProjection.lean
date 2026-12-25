import AdS4CFT3.D4FluxActualFormCartanBasis
import AdS4CFT3.D4FluxActualFormChargeProjection

/-! # Actual full Cartan projector for ambient harmonic and transverse forms

Filter the genuine finite null tensor basis support by the
whole four-vector of eigenvalues of the independent real
generators. This is literally a linear projection onto
their four simultaneous character space. A linear map
commuting with each real plane generator commutes with
the filter, in particular the original d, codiff, radial,
wedge, Laplace, degree and mixed lifting operators. The
actual middle-grade Hodge decomposition is also preserved.
-/ 
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanProjection
open D4FluxActualFormCartanGenerator
  (planeGenerator formCartan formCartan_mem true_form_cartan_map formCartan_hodge
    plane_d plane_c plane_radial plane_wedge plane_lap plane_euler plane_degree plane_radius plane_mixed)
open D4FluxActualFormCartanBasis (formWeightVector formPlaneWeight true_form_basis_Cartan)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualNullFormGradedShell (Index diagCoeff)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientFormOscillator (End exterior codiff radial wedgeRadial lap euler degree)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open D4FluxAmbientMixedHarmonicLift (mixed)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def formCartanProject (q:Fin 4→ℤ):End Form:=
  nullTensorBasis.constr ℂ fun i=>if formWeightVector i.1 i.2=q then nullTensorBasis i else 0

theorem form_project_basis (q:Fin 4→ℤ) (i:Index):
    formCartanProject q (nullTensorBasis i)=if formWeightVector i.1 i.2=q then nullTensorBasis i else 0:=
  Module.Basis.constr_basis _ _ _ _

theorem form_project_coeff (q:Fin 4→ℤ) (T:Form) (i:Index):
    nullTensorBasis.repr (formCartanProject q T) i=
      if formWeightVector i.1 i.2=q then nullTensorBasis.repr T i else 0:=by
  have E:∀j:Index,formCartanProject q (nullTensorBasis j)=
      (if formWeightVector j.1 j.2=q then (1:ℂ) else 0) • nullTensorBasis j:=by
    intro j
    rw [form_project_basis]
    split <;>simp
  rw [diagCoeff _ _ E]
  split <;>simp

theorem plane_generator_coeff (a:Fin 4) (T:Form) (i:Index):
    nullTensorBasis.repr (planeGenerator a T) i=
      (Complex.I*(formPlaneWeight a i.1 i.2:ℂ))*nullTensorBasis.repr T i:=by
  apply diagCoeff
  intro j
  exact (formCartan_mem _ _).mp (true_form_basis_Cartan j.1 j.2) a

theorem true_Cartan_support {q:Fin 4→ℤ} {T:Form} (H:T∈formCartan q)
    {i:Index} (N:nullTensorBasis.repr T i≠0):formWeightVector i.1 i.2=q:=by
  funext a
  have E:=congrArg (fun T:Form=>nullTensorBasis.repr T i) ((formCartan_mem _ _).mp H a)
  rw [plane_generator_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
  change formPlaneWeight a i.1 i.2=q a
  exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ N E)

theorem true_Cartan_project_mem (q:Fin 4→ℤ) (T:Form):formCartanProject q T∈formCartan q:=by
  apply (formCartan_mem _ _).mpr
  intro a
  apply nullTensorBasis.repr.injective
  ext i
  rw [plane_generator_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul,form_project_coeff]
  by_cases E:formWeightVector i.1 i.2=q
  · rw [if_pos E,show formPlaneWeight a i.1 i.2=q a from congrFun E a]
  · simp [E]

theorem true_Cartan_project_fixed {q:Fin 4→ℤ} {T:Form} (H:T∈formCartan q):
    formCartanProject q T=T:=by
  apply nullTensorBasis.repr.injective
  ext i
  rw [form_project_coeff]
  by_cases E:nullTensorBasis.repr T i=0
  · simp [E]
  · rw [if_pos (true_Cartan_support H E)]

theorem true_Cartan_project_other {q r:Fin 4→ℤ} {T:Form} (H:T∈formCartan r) (N:r≠q):
    formCartanProject q T=0:=by
  apply nullTensorBasis.repr.injective
  ext i
  rw [form_project_coeff,map_zero,Finsupp.zero_apply]
  by_cases E:formWeightVector i.1 i.2=q
  · rw [if_pos E]
    by_contra Z
    exact N ((true_Cartan_support H Z).symm.trans E)
  · rw [if_neg E]

theorem true_form_Cartan_project_commute (q:Fin 4→ℤ) (L:End Form)
    (H:∀a:Fin 4,∀T:Form,planeGenerator a (L T)=L (planeGenerator a T)) (T:Form):
    formCartanProject q (L T)=L (formCartanProject q T):=by
  have E:(formCartanProject q).comp L=L.comp (formCartanProject q):=by
    apply nullTensorBasis.ext
    intro i
    simp only [LinearMap.comp_apply,form_project_basis]
    have A:=true_form_cartan_map H (true_form_basis_Cartan i.1 i.2)
    by_cases W:formWeightVector i.1 i.2=q
    · rw [if_pos W,true_Cartan_project_fixed (W ▸ A)]
    · rw [if_neg W,true_Cartan_project_other A W,map_zero]
  exact DFunLike.congr_fun E T

theorem project_plane_d (q:Fin 4→ℤ) (T:Form):
    formCartanProject q (exterior actual T)=exterior actual (formCartanProject q T):=
  true_form_Cartan_project_commute q _ plane_d T
theorem project_plane_c (q:Fin 4→ℤ) (T:Form):
    formCartanProject q (codiff actual T)=codiff actual (formCartanProject q T):=
  true_form_Cartan_project_commute q _ plane_c T
theorem project_plane_radial (q:Fin 4→ℤ) (T:Form):
    formCartanProject q (radial actual T)=radial actual (formCartanProject q T):=
  true_form_Cartan_project_commute q _ plane_radial T
theorem project_plane_wedge (q:Fin 4→ℤ) (T:Form):
    formCartanProject q (wedgeRadial actual T)=wedgeRadial actual (formCartanProject q T):=
  true_form_Cartan_project_commute q _ plane_wedge T
theorem project_plane_euler (q:Fin 4→ℤ) (T:Form):
    formCartanProject q (euler actual T)=euler actual (formCartanProject q T):=
  true_form_Cartan_project_commute q _ plane_euler T
theorem project_plane_degree (q:Fin 4→ℤ) (T:Form):
    formCartanProject q (degree actual T)=degree actual (formCartanProject q T):=
  true_form_Cartan_project_commute q _ plane_degree T
theorem project_plane_lap (q:Fin 4→ℤ) (T:Form):
    formCartanProject q (lap actual T)=lap actual (formCartanProject q T):=
  true_form_Cartan_project_commute q _ plane_lap T
theorem project_plane_radius (q:Fin 4→ℤ) (T:Form):
    formCartanProject q (radiusSquare actual T)=radiusSquare actual (formCartanProject q T):=
  true_form_Cartan_project_commute q _ plane_radius T
theorem project_plane_mixed (q:Fin 4→ℤ) (n p:ℂ) (T:Form):
    formCartanProject q (mixed actual n p T)=mixed actual n p (formCartanProject q T):=
  true_form_Cartan_project_commute q _ (fun a=>plane_mixed a n p) T

end D4FluxActualFormCartanProjection
#print axioms AdS4CFT3.D4FluxActualFormCartanProjection.true_form_Cartan_project_commute
