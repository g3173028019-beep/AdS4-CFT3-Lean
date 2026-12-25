import AdS4CFT3.D4FluxActualOneFormCartesianCoordinates

/-! # Actual homogeneous coexact one-form Cartesian harmonic coordinates

The genuine original singleton coefficient inverse identifies
each original homogeneous tangential harmonic one-form with
its actual Cartesian harmonic field, tangent and divergencefree.
The divergence vanishes by the true normal-Laplacian identity.
Conversely the actual vectorForm map retains the same original
one-form constraints. This is the genuine geometric submodule
equivalence independent of the pending refined rank-map kernel.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormHarmonicCoordinates
open D4FluxActualOneFormCartesianCoordinates
open D4FluxActualVectorSpinCoexactBridge (vectorForm vectorForm_tangent form_radial)
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorPolynomialTT
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualAmbientFormEvaluation (coeff coeff_euler)
open D4FluxActualHaarFormHilbertRestriction (coeff_derivative)
open D4FluxAmbientFormOscillator (Axis degree euler lap radial compose_apply)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic tangent_mem)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem actual_form_coeff_lap (s:S) (T:Form):
    coeff s (lap actual T)=scalarLap (coeff s T):=by
  simp only [lap,compose_apply,map_sum,coeff_derivative,scalarLap_apply]

theorem readOne_harmonic_of_tangent {n:ℕ} {T:Form} (H:T∈tangentHarmonic actual (n:ℂ) 1):
    vH n (readOne T):=by
  have E:=(tangent_mem actual _ _ _).mp H
  intro i
  unfold readOne
  refine ⟨?_,?_⟩
  · have P:=congrArg (coeff ({i}:S)) E.1.1.1
    rwa [coeff_euler,map_smul] at P
  · have P:=congrArg (coeff ({i}:S)) E.1.2
    rwa [actual_form_coeff_lap,map_zero] at P

theorem readOne_normal_of_tangent {n:ℕ} {T:Form} (H:T∈tangentHarmonic actual (n:ℂ) 1):
    vN (readOne T)=0:=by
  have E:=(tangent_mem actual _ _ _).mp H
  apply scalarEmbed_inj
  rw [←form_radial,actual_write_readOne E.1.1.2,E.2,map_zero]

theorem readOne_div_of_tangent {n:ℕ} {T:Form} (H:T∈tangentHarmonic actual (n:ℂ) 1):
    vD (readOne T)=0:=by
  have E:=vN_lap (readOne_harmonic_of_tangent H)
  rw [readOne_normal_of_tangent H,map_zero] at E
  exact (smul_eq_zero.mp E.symm).resolve_left (by norm_num: (2:ℂ)≠0)


def tangentVector (n:ℕ):Submodule ℂ VecField where
  carrier:={v|vH n v∧vN v=0∧vD v=0}
  zero_mem':=⟨fun _=>h_zero n,by simp [vN],by simp [vD]⟩
  add_mem':=by
    intro v w H G
    refine ⟨fun i=>h_add (H.1 i) (G.1 i),?_,?_⟩
    · rw [vN_add,H.2.1,G.2.1,add_zero]
    · rw [vD_add,H.2.2,G.2.2,add_zero]
  smul_mem':=by
    intro c v H
    exact ⟨fun i=>h_smul c (H.1 i),by rw [vN_smul,H.2.1,smul_zero],by rw [vD_smul,H.2.2,smul_zero]⟩

def actual_oneForm_harmonic_equiv (n:ℕ):
    tangentVector n≃ₗ[ℂ]tangentHarmonic actual (n:ℂ) 1 where
  toFun v:=⟨vectorForm v.val,vectorForm_tangent v.2⟩
  invFun T:=⟨readOne T.val,readOne_harmonic_of_tangent T.2,readOne_normal_of_tangent T.2,readOne_div_of_tangent T.2⟩
  left_inv v:=Subtype.ext (actual_readOne_write v.val)
  right_inv T:=Subtype.ext (actual_write_readOne ((tangent_mem actual _ _ _).mp T.2).1.1.2)
  map_add' v w:=Subtype.ext (map_add vectorFormLin v.val w.val)
  map_smul' c v:=Subtype.ext (map_smul vectorFormLin c v.val)

end D4FluxActualOneFormHarmonicCoordinates
#print axioms AdS4CFT3.D4FluxActualOneFormHarmonicCoordinates.actual_oneForm_harmonic_equiv
