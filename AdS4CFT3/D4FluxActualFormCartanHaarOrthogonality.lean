import AdS4CFT3.D4FluxActualFormCartanGenerator
import AdS4CFT3.D4FluxActualHaarExteriorAdjoint

/-! # Independent angular Cartan orthogonality by the actual infinitesimal Green identity

It is enough to use the literal real infinitesimal orbital
rotation and the real exterior creation-contraction rotation.
Each is skew-adjoint in the original round Haar pairing, the
first by sphere measure invariance and the second by actual
graded normal-coframe wedge/contraction adjoints. This gives
orthogonality for distinct four-tuples of form Cartan weights
even if their Hopf sums coincide. No exterior matrix norm
or claimed unitary character-space model is assumed.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanHaarOrthogonality
open D4FluxActualFormCartanGenerator (planeGenerator formCartan formCartan_mem)
open D4FluxActualAmbientExteriorForms (Form P actual)
open D4FluxAmbientFormOscillator (Axis degree)
open D4FluxAmbientFormGradeShift (degree_c)
open D4FluxAmbientFormRotationCovariance (coordinateRot exteriorRot totalRot coord_apply ext_apply)
open D4FluxActualHaarFormHilbertRestriction (H Grade coordinates restrict restrict_coordinate coeff_coordinate coeff_derivative)
open D4FluxActualAmbientFormEvaluation (coeff)
open D4FluxActualHaarExteriorAdjoint (wedge_contract)
open D4FluxRealSphereRotationalGreen (pair generator green_rotation poly_deriv)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem orbital_coeff (i j:Axis) (s:D4FluxActualAmbientHodgeStar.S) (T:Form):
    coeff s (coordinateRot actual i j T)=generator i j (coeff s T):=by
  simp only [coord_apply,map_sub,coeff_coordinate,coeff_derivative,generator]

theorem orbital_Haar_skew (p:ℕ) (i j:Axis) (T U:Form):
    inner ℂ (restrict p (coordinateRot actual i j T)) (restrict p U)+
      inner ℂ (restrict p T) (restrict p (coordinateRot actual i j U))=0:=by
  rw [PiLp.inner_apply,PiLp.inner_apply,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro s _
  change inner ℂ (coordinates p (restrict p (coordinateRot actual i j T)) s) (coordinates p (restrict p U) s)+
    inner ℂ (coordinates p (restrict p T) s) (coordinates p (restrict p (coordinateRot actual i j U)) s)=0
  simp only [restrict_coordinate,orbital_coeff]
  exact green_rotation i j _ _ _ _ (poly_deriv i j (coeff s.val T)) (poly_deriv i j (coeff s.val U))

theorem contract_lower_grade (p:ℕ) (i:Axis) {T:Form} (D:degree actual T=((p+1:ℕ):ℂ) • T):
    degree actual (actual.c i T)=(p:ℂ) • actual.c i T:=by
  rw [degree_c,D,map_smul]
  push_cast
  module

theorem exterior_Haar_skew (p:ℕ) (i j:Axis) {T U:Form}
    (D:degree actual T=((p+1:ℕ):ℂ) • T) (E:degree actual U=((p+1:ℕ):ℂ) • U):
    inner ℂ (restrict (p+1) (exteriorRot actual i j T)) (restrict (p+1) U)+
      inner ℂ (restrict (p+1) T) (restrict (p+1) (exteriorRot actual i j U))=0:=by
  simp only [ext_apply,map_sub,inner_sub_left,inner_sub_right]
  rw [wedge_contract p i (contract_lower_grade p j D) E,wedge_contract p j (contract_lower_grade p i D) E]
  have A':inner ℂ (restrict (p+1) T) (restrict (p+1) (actual.w i (actual.c j U)))=
      inner ℂ (restrict p (actual.c i T)) (restrict p (actual.c j U)):=by
    rw [←inner_conj_symm (restrict (p+1) T) (restrict (p+1) (actual.w i (actual.c j U))),
      wedge_contract p i (contract_lower_grade p j E) D,inner_conj_symm]
  have B':inner ℂ (restrict (p+1) T) (restrict (p+1) (actual.w j (actual.c i U)))=
      inner ℂ (restrict p (actual.c j T)) (restrict p (actual.c i U)):=by
    rw [←inner_conj_symm (restrict (p+1) T) (restrict (p+1) (actual.w j (actual.c i U))),
      wedge_contract p j (contract_lower_grade p i E) D,inner_conj_symm]
  rw [A',B']
  abel

theorem actual_form_Cartan_skew (p:ℕ) (a:Fin 4) {T U:Form}
    (D:degree actual T=((p+1:ℕ):ℂ) • T) (E:degree actual U=((p+1:ℕ):ℂ) • U):
    inner ℂ (restrict (p+1) (planeGenerator a T)) (restrict (p+1) U)+
      inner ℂ (restrict (p+1) T) (restrict (p+1) (planeGenerator a U))=0:=by
  simp only [planeGenerator,totalRot,LinearMap.add_apply,map_add,inner_add_left,inner_add_right]
  rw [show ∀x y z w:ℂ,(x+y)+(z+w)=(x+z)+(y+w) by intro x y z w;abel]
  rw [orbital_Haar_skew,exterior_Haar_skew p _ _ D E,add_zero]

theorem unequal_actual_form_Cartan_orthogonal (p:ℕ) {q r:Fin 4→ℤ} {T U:Form}
    (D:degree actual T=((p+1:ℕ):ℂ) • T) (E:degree actual U=((p+1:ℕ):ℂ) • U)
    (Q:T∈formCartan q) (R:U∈formCartan r) (N:q≠r):
    inner ℂ (restrict (p+1) T) (restrict (p+1) U)=0:=by
  classical
  have A:∃a:Fin 4,q a≠r a:=by
    by_contra H
    push_neg at H
    exact N (funext H)
  obtain ⟨a,ha⟩:=A
  have G:=actual_form_Cartan_skew p a D E
  rw [(formCartan_mem _ _).mp Q a,(formCartan_mem _ _).mp R a,map_smul,map_smul,inner_smul_left,inner_smul_right] at G
  have H:(starRingEnd ℂ) (Complex.I*(q a:ℂ))= -Complex.I*(q a:ℂ):=by
    simp [Complex.star_def,map_mul,Complex.conj_I]
  rw [H,←add_mul] at G
  refine (mul_eq_zero.mp G).resolve_left ?_
  intro Z
  have V:Complex.I*((r a:ℂ)-(q a:ℂ))=0:=by
    calc
      _=(-Complex.I*(q a:ℂ))+(Complex.I*(r a:ℂ)):=by ring
      _=0:=Z
  have K:((r a:ℂ)-(q a:ℂ))=0:=(mul_eq_zero.mp V).resolve_left Complex.I_ne_zero
  exact ha (by exact_mod_cast (sub_eq_zero.mp K).symm)

end D4FluxActualFormCartanHaarOrthogonality
#print axioms AdS4CFT3.D4FluxActualFormCartanHaarOrthogonality.unequal_actual_form_Cartan_orthogonal
