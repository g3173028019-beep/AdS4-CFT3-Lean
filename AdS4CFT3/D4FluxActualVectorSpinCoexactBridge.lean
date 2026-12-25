import AdS4CFT3.D4FluxActualAllDegreeVectorSpinCoupling
import AdS4CFT3.D4FluxActualCoexactFormLayers

/-! # Actual coexact spherical vector layer underlying every TT spinor-vector coefficient

Convert each true polynomial harmonic vector v into the
actual ambient grade-one exterior form via the already
checked scalar embedding and creation operators. Its
Euler degree and true Laplacian are coefficientwise, the
form grade is one, and its actual radial contraction is
precisely the scalar embedding of the original Cartesian
tangency expression.

Thus a genuine transverse harmonic spinor-vector's fixed
Fock coefficient vector becomes a real ambient
tangential harmonic one-form. Its actual Haar restriction
lies in the previously proved complete coexact vector
angular layer at the corresponding degree (zero
polynomial degree cannot produce a nonzero tangent
one-form). This is the sought all-degree actual vector
angular field link, not a new independent choice of
vector harmonics or an abstract SO(8) branching rule.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualVectorSpinCoexactBridge
open D4FluxActualAllDegreeVectorSpinCoupling (SpinVector coefficient vectorHarmonic true_vector_components)
open D4FluxActualTensorVectorHarmonic (vN vH)
open D4FluxActualTensorPolynomialTT (VecField scalarEmbed scalarEmbed_apply scalarEmbed_euler scalarEmbed_grade scalarEmbed_lap scalarEmbed_X)
open D4FluxActualAmbientExteriorForms (P Form actual right_tmul cA)
open D4FluxAmbientFormOscillator (Axis euler degree lap radial compose_apply)
open D4FluxAmbientFormGradeShift (degree_w euler_w)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic tangent_mem)
open D4FluxActualHaarFormHilbertRestriction (restrict H)
open D4FluxActualCoexactFormLayers (coexactLayer finite_layer_exact physical_zero)
open D4FluxActualHaarWeakTangentFormSpectrum (physicalLayer)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxRaritaWeylCliffordAlgebra (tangency)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

def vectorForm (v:VecField):Form:=∑i:Axis,actual.w i (scalarEmbed (v i))

theorem scalar_contract (i:Axis) (f:P):actual.c i (scalarEmbed f)=0:=by
  simp only [scalarEmbed_apply,actual,right_tmul,cA,CliffordAlgebra.contractLeft_one,TensorProduct.tmul_zero]

theorem created_contract (i j:Axis) (f:P):
    actual.c i (actual.w j (scalarEmbed f))=if i=j then scalarEmbed f else 0:=by
  have H:=actual.cw i j (scalarEmbed f)
  rw [scalar_contract,map_zero,add_zero] at H
  exact H

theorem form_euler {n:ℕ} {v:VecField} (h:vH n v):euler actual (vectorForm v)=(n:ℂ) • vectorForm v:=by
  unfold vectorForm
  simp only [map_sum,euler_w,scalarEmbed_euler,fun i=>(h i).1,map_smul,Finset.smul_sum]
theorem form_degree (v:VecField):degree actual (vectorForm v)=(1:ℂ) • vectorForm v:=by
  unfold vectorForm
  simp only [map_sum,degree_w,scalarEmbed_grade,map_zero,zero_add,one_smul]
theorem form_lap {n:ℕ} {v:VecField} (h:vH n v):lap actual (vectorForm v)=0:=by
  unfold vectorForm
  simp only [map_sum,D4FluxAmbientFormOscillator.lap_w,scalarEmbed_lap,fun i=>(h i).2,
    map_zero,Finset.sum_const_zero]

theorem form_radial (v:VecField):radial actual (vectorForm v)=scalarEmbed (vN v):=by
  rw [radial,compose_apply]
  unfold vectorForm
  simp only [map_sum,←actual.xc,created_contract]
  have E (i:Axis):(∑j:Axis,actual.x i (if i=j then scalarEmbed (v j) else 0))=
      actual.x i (scalarEmbed (v i)):=by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  simp only [E,scalarEmbed_X,vN,map_sum]

theorem vectorForm_tangent {n:ℕ} {v:VecField} (h:vectorHarmonic n v):
    vectorForm v∈tangentHarmonic actual (n:ℂ) (1:ℂ):=by
  apply (tangent_mem actual _ _ _).mpr
  refine ⟨⟨⟨form_euler h.1,form_degree v⟩,form_lap h.1⟩,?_⟩
  rw [form_radial,h.2.1,map_zero]

theorem actual_coexact_membership {n:ℕ} {v:VecField} (h:vectorHarmonic (n+1) v):
    restrict 1 (vectorForm v)∈coexactLayer n 1:=by
  rw [finite_layer_exact n 0]
  exact ⟨vectorForm v,vectorForm_tangent h,rfl⟩

theorem true_RS_coexact_coefficients (n:ℕ) (w:SpinVector)
    (hm:∀i,mono D4FluxRaritaActualPolynomialOps.actual ((n+1:ℕ):ℂ) (w i)) (ht:tangency D4FluxRaritaActualPolynomialOps.actual w=0) (c:Bool) (s:Ket):
    restrict 1 (vectorForm (coefficient w c s))∈coexactLayer n 1:=
  actual_coexact_membership (true_vector_components hm ht c s)

theorem degree_zero_field_absent {w:SpinVector}
    (hm:∀i,mono D4FluxRaritaActualPolynomialOps.actual (0:ℂ) (w i)) (ht:tangency D4FluxRaritaActualPolynomialOps.actual w=0) (c:Bool) (s:Ket):
    restrict 1 (vectorForm (coefficient w c s))=0:=by
  have h:vectorHarmonic 0 (coefficient w c s):=true_vector_components hm ht c s
  have E:restrict 1 (vectorForm (coefficient w c s))∈physicalLayer 0 0:=
    ⟨vectorForm (coefficient w c s),vectorForm_tangent h,rfl⟩
  rw [physical_zero 0] at E
  exact E

end D4FluxActualVectorSpinCoexactBridge
#print axioms AdS4CFT3.D4FluxActualVectorSpinCoexactBridge.true_RS_coexact_coefficients
