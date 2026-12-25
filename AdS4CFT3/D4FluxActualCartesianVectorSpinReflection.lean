import AdS4CFT3.D4FluxActualSpinHopfReflectionHaar
import AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates
import AdS4CFT3.D4FluxActualVectorSpinContinuousCharge

/-! # Genuine geometric reflection of the actual vector-spinor

The four-imaginary-axis orthogonal reflection contributes its
real sign to each Cartesian vector component and the genuine
Spin reflection to its Weyl polarization. In the actual null
coframe the sign swaps the two vector slots in every plane.
The true Cartesian tangency contraction therefore intertwines
with the same reflected ordinary spinor, while the full vector
weight and every physical deck residue are reversed. This
preserves the actual monogenic/tangent constraints underlying
the entire transverse angular tower.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartesianVectorSpinReflection
open D4FluxActualCartesianSpinHopfReflection (reflectCart cart_involution cart_reflect_monogenic cart_reflect_charge cart_reflect_selected)
open D4FluxActualSpinHopfReflectionHaar (reflected_component)
open D4FluxActualFourPlaneHopfReflectionGeometry (realSign realSign_sq mirrorPoly mirror_X mirrorX)
open D4FluxActualNullSpinHopfReflectionCharge (actual_weight_dual)
open D4FluxActualNullSpinHopfReflection (dualEquiv)
open D4FluxRaritaHopfNullClifford (dual dual_involutive)
open D4FluxActualNullCoframeTransform (nullCov realCov nullify weight positive evenAxis oddAxis plane positive_even positive_odd)
open D4FluxActualTensorNullCoordinates (realCov_eval)
open D4FluxActualComplexPlaneRadialEuler (even_odd_ne)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots read_write write_read vector_selected_iff physicalVectorSelected)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged vector_charge_iff)
open D4FluxActualSpinHarmonicDeckRank (selectedField)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values Kernel)
open D4FluxRaritaActualPolynomialOps (P F actual x x_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

def reflectVector:(Axis→F)→ₗ[ℂ](Axis→F) where
  toFun w i:=(realSign i:ℂ) • reflectCart (w i)
  map_add' u v:=by funext i;simp [map_add,smul_add]
  map_smul' a w:=by
    funext i
    change (realSign i:ℂ) • reflectCart (a • w i)=a • ((realSign i:ℂ) • reflectCart (w i))
    rw [map_smul]
    exact smul_comm _ _ _

theorem vector_apply (w:Axis→F) (i:Axis):
    reflectVector w i=(realSign i:ℂ) • reflectCart (w i):=rfl

theorem vector_involution (w:Axis→F):reflectVector (reflectVector w)=w:=by
  funext i
  rw [vector_apply,vector_apply,map_smul,cart_involution,smul_smul,←pow_two]
  have H:(realSign i:ℂ)^2=1:=by exact_mod_cast realSign_sq i
  rw [H,one_smul]

theorem actual_coordinate_reflection (i:Axis) (f:F):
    reflectCart (actual.X i f)=(realSign i:ℂ) • actual.X i (reflectCart f):=by
  funext c s
  have E:actual.X i=x i:=rfl
  rw [reflected_component,E,x_apply,map_mul,mirror_X,mirrorX,Pi.smul_apply,Pi.smul_apply,x_apply,
    reflected_component]
  simp only [smul_eq_C_mul]
  ring

theorem actual_tangent_reflection (w:Axis→F):
    reflectCart (tangency actual w)=tangency actual (reflectVector w):=by
  unfold tangency
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_coordinate_reflection,vector_apply,map_smul]

theorem plane_dual : ∀i:Axis,plane (dual i)=plane i:=by decide

theorem reflected_null_covector (i a:Axis):
    (realSign a:ℂ)*nullCov i a=nullCov (dual i) a:=by
  unfold nullCov nullify
  simp only [plane_dual,actual_weight_dual,Pi.add_apply,Pi.smul_apply,smul_eq_mul,realCov_eval,Int.cast_neg]
  by_cases H:a=evenAxis (plane i)
  · subst a
    have N:oddAxis (plane i)≠evenAxis (plane i):=Ne.symm (even_odd_ne _ _)
    simp [N,realSign,positive_even]
  · by_cases J:a=oddAxis (plane i)
    · subst a
      have N:evenAxis (plane i)≠oddAxis (plane i):=even_odd_ne _ _
      simp [N,realSign,positive_odd] <;>ring
    · have A:evenAxis (plane i)≠a:=Ne.symm H
      have B:oddAxis (plane i)≠a:=Ne.symm J
      simp [A,B]

theorem reflect_write (v:Axis→F):
    reflectVector (writeSlots v)=writeSlots (fun i=>reflectCart (v (dual i))):=by
  funext a
  rw [vector_apply]
  unfold writeSlots
  simp only [map_sum,map_smul,Finset.smul_sum,smul_smul]
  calc
    _=∑i:Axis,nullCov (dual i) a • reflectCart (v i):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [reflected_null_covector]
    _=∑i:Axis,nullCov i a • reflectCart (v (dual i)):=by
      have E:=Equiv.sum_comp dualEquiv (fun i:Axis=>nullCov i a • reflectCart (v (dual i)))
      simpa only [dualEquiv,Equiv.coe_fn_mk,dual_involutive] using E

theorem reflect_read (w:Axis→F) (i:Axis):
    readSlots (reflectVector w) i=reflectCart (readSlots w (dual i)):=by
  have E:reflectVector w=writeSlots (fun i=>reflectCart (readSlots w (dual i))):=by
    conv_lhs=>rw [←write_read w]
    rw [reflect_write]
  rw [E,read_write]

theorem actual_vector_charge_reverse {q:ℤ} {w:Axis→F} (H:vectorCharged q w):
    vectorCharged (-q) (reflectVector w):=by
  apply (vector_charge_iff _ _).mpr
  intro i
  rw [reflect_read]
  have E:=cart_reflect_charge ((vector_charge_iff _ _).mp H (dual i))
  rw [actual_weight_dual,show -(q- -weight i)= -q-weight i by ring] at E
  exact E

theorem actual_vector_selected_reverse {k:ℕ} (hk:0<k) {m:ℤ} {w:Axis→F}
    (H:physicalVectorSelected k m w):physicalVectorSelected k (-m) (reflectVector w):=by
  apply (vector_selected_iff _ _ _).mpr
  intro i
  rw [reflect_read]
  have E:=cart_reflect_selected hk ((vector_selected_iff _ _ _).mp H (dual i))
  rw [actual_weight_dual,show -(m- -weight i)= -m-weight i by ring] at E
  exact E

def reflectMono (b:Bool) (p:ℕ):MonoVector b p→ₗ[ℂ]MonoVector b p where
  toFun w i:=(realSign i:ℂ) • ⟨reflectCart (w i).val,cart_reflect_monogenic (w i).2⟩
  map_add' u v:=by
    funext i
    apply Subtype.ext
    simp [map_add,smul_add]
  map_smul' a w:=by
    funext i
    apply Subtype.ext
    change (realSign i:ℂ) • reflectCart (a • (w i).val)=
      a • ((realSign i:ℂ) • reflectCart (w i).val)
    rw [map_smul]
    exact smul_comm _ _ _

theorem reflectMono_values (b:Bool) (p:ℕ) (w:MonoVector b p):
    values b p (reflectMono b p w)=reflectVector (values b p w):=rfl

theorem mono_involution (b:Bool) (p:ℕ) (w:MonoVector b p):
    reflectMono b p (reflectMono b p w)=w:=by
  funext i
  apply Subtype.ext
  have H:values b p (reflectMono b p (reflectMono b p w))=values b p w:=by
    rw [reflectMono_values,reflectMono_values,vector_involution]
  exact congrFun H i

end D4FluxActualCartesianVectorSpinReflection
#print axioms AdS4CFT3.D4FluxActualCartesianVectorSpinReflection.actual_tangent_reflection
#print axioms AdS4CFT3.D4FluxActualCartesianVectorSpinReflection.actual_vector_selected_reverse
