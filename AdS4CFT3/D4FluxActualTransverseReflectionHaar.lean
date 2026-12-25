import AdS4CFT3.D4FluxActualTransverseKernelReflection
import AdS4CFT3.D4FluxActualPositiveTransverseHaarMap
import AdS4CFT3.D4FluxActualPositiveTransverseHaarRank

/-! # Actual Hermitian isometry of the reflected transverse physical angular fields

Sum the verified genuine Weyl Haar pairing over every real vector
slot. The extra real vector reflection sign squares to one, and
the actual normal slash intertwines the same Spin reflection.
Identify this pairing explicitly with the previously constructed
faithful coexact negative and positive transverse Haar embeddings.
The actual Cartesian transverse kernel reflection therefore
preserves the entire true physical Hermitian pairing of both
signed branches, rather than just their dimensions.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTransverseReflectionHaar
open D4FluxActualTransverseSpinOppositeCharge (kernelReflect kernel_reflect_values)
open D4FluxActualCartesianVectorSpinReflection (reflectVector vector_apply)
open D4FluxActualCartesianSpinHopfReflection (reflectCart actual_slash_reflection)
open D4FluxActualSpinHopfReflectionHaar (actual_Haar_field_reflection)
open D4FluxActualFourPlaneHopfReflectionGeometry (realSign realSign_sq)
open D4FluxActualRealScalarSpinGradientNorm (Field fieldPair)
open D4FluxActualHaarAmbientGradientEnergy (pairing_smul_left pairing_smul_right)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualOrdinaryHaarRankFromFischer (slash_evaluation)
open D4FluxActualTransverseRankFromScalarFischer (Kernel values coexactEquiv)
open D4FluxActualVectorSpinFiniteSource (transverseSource assemble recover_component)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert sphereHaar sphereHaar_coords TTmap)
open D4FluxActualPositiveTransverseHaarRank (positiveSphereHaar positive_coords componentField componentField_apply)
open D4FluxActualPositiveTransverseHaarRank (positiveTTmap)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open D4FluxEightCliffordChiralRealization (Ket)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def vectorPair (b:Bool) (u v:Axis→F):ℂ:=
  ∑i:Axis,fieldPair (evaluated b (u i)) (evaluated b (v i))

theorem eval_smul (b:Bool) (a:ℂ) (f:F):
    evaluated b (a • f)=a • evaluated b f:=by
  funext s
  exact map_smul evalPoly a (f b s)

theorem sign_norm (i:Axis):star (realSign i:ℂ)*(realSign i:ℂ)=1:=by
  rw [show star (realSign i:ℂ)=(realSign i:ℂ) by simp,←pow_two]
  exact_mod_cast realSign_sq i

theorem field_sign_pair (i:Axis) (u v:Field):
    fieldPair ((realSign i:ℂ) • u) ((realSign i:ℂ) • v)=fieldPair u v:=by
  unfold fieldPair
  apply Finset.sum_congr rfl
  intro s _
  rw [Pi.smul_apply,Pi.smul_apply,pairing_smul_left,pairing_smul_right,←mul_assoc,sign_norm,one_mul]

theorem actual_vector_reflection_pair (b:Bool) (u v:Axis→F):
    vectorPair b (reflectVector u) (reflectVector v)=vectorPair b u v:=by
  unfold vectorPair
  apply Finset.sum_congr rfl
  intro i _
  rw [vector_apply,vector_apply,eval_smul,eval_smul,field_sign_pair,actual_Haar_field_reflection]

theorem vector_slash_reflection (w:Axis→F):
    (fun i=>slash actual (reflectVector w i))=reflectVector (fun i=>slash actual (w i)):=by
  funext i
  rw [vector_apply,map_smul,←actual_slash_reflection,vector_apply]

theorem assembled_component (b:Bool) (p:ℕ) (u:transverseSource b p) (i:Axis) (s:Ket):
    assemble b p u.val i b s=(u.val s).val i:=by
  exact congrFun (recover_component b p u.val s) i

theorem actual_negative_source_pair (b:Bool) (p:ℕ) (u v:transverseSource b p):
    inner ℂ (TTmap b p u) (TTmap b p v)=vectorPair b (assemble b p u.val) (assemble b p v.val):=by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  unfold vectorPair
  apply Finset.sum_congr rfl
  intro i _
  unfold fieldPair
  apply Finset.sum_congr rfl
  intro s _
  change inner ℂ ((PiLp.continuousLinearEquiv 2 ℂ _ (sphereHaar p u.val)) (i,s))
    ((PiLp.continuousLinearEquiv 2 ℂ _ (sphereHaar p v.val)) (i,s))=_
  rw [sphereHaar_coords,sphereHaar_coords]
  simp only [evaluated,assembled_component]
  rfl

theorem actual_positive_source_pair (b:Bool) (p:ℕ) (u v:transverseSource (!b) p):
    inner ℂ (positiveTTmap b p u) (positiveTTmap b p v)=
      vectorPair b (fun i=>slash actual (assemble (!b) p u.val i))
        (fun i=>slash actual (assemble (!b) p v.val i)):=by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  unfold vectorPair
  apply Finset.sum_congr rfl
  intro i _
  unfold fieldPair
  apply Finset.sum_congr rfl
  intro s _
  change inner ℂ ((PiLp.continuousLinearEquiv 2 ℂ _ (positiveSphereHaar b p u.val)) (i,s))
    ((PiLp.continuousLinearEquiv 2 ℂ _ (positiveSphereHaar b p v.val)) (i,s))=_
  rw [positive_coords,positive_coords]
  have A:componentField p i u.val=evaluated (!b) (assemble (!b) p u.val i):=by
    funext t
    rw [componentField_apply]
    simp only [evaluated,assembled_component]
  have B:componentField p i v.val=evaluated (!b) (assemble (!b) p v.val i):=by
    funext t
    rw [componentField_apply]
    simp only [evaluated,assembled_component]
  rw [A,B,←slash_evaluation,←slash_evaluation]
  rfl

theorem actual_coexact_values (b:Bool) (p:ℕ) (w:Kernel b p):
    assemble b p ((coexactEquiv b p).symm w).val=values b p w.val:=by
  have E:coexactEquiv b p ((coexactEquiv b p).symm w)=w:=(coexactEquiv b p).apply_symm_apply w
  exact congrArg (fun z:Kernel b p=>values b p z.val) E

def kernelNegative (b:Bool) (p:ℕ):Kernel b p→ₗ[ℂ]Hilbert:=
  (TTmap b p).comp (coexactEquiv b p).symm.toLinearMap
def kernelPositive (b:Bool) (p:ℕ):Kernel (!b) p→ₗ[ℂ]Hilbert:=
  (positiveTTmap b p).comp (coexactEquiv (!b) p).symm.toLinearMap

theorem kernel_negative_pair (b:Bool) (p:ℕ) (u v:Kernel b p):
    inner ℂ (kernelNegative b p u) (kernelNegative b p v)=
      vectorPair b (values b p u.val) (values b p v.val):=by
  change inner ℂ (TTmap b p ((coexactEquiv b p).symm u))
    (TTmap b p ((coexactEquiv b p).symm v))=_
  rw [actual_negative_source_pair,actual_coexact_values,actual_coexact_values]

theorem kernel_positive_pair (b:Bool) (p:ℕ) (u v:Kernel (!b) p):
    inner ℂ (kernelPositive b p u) (kernelPositive b p v)=
      vectorPair b (fun i=>slash actual (values (!b) p u.val i))
        (fun i=>slash actual (values (!b) p v.val i)):=by
  change inner ℂ (positiveTTmap b p ((coexactEquiv (!b) p).symm u))
    (positiveTTmap b p ((coexactEquiv (!b) p).symm v))=_
  rw [actual_positive_source_pair,actual_coexact_values,actual_coexact_values]

theorem physical_negative_kernel_unitary (b:Bool) (p:ℕ) (u v:Kernel b p):
    inner ℂ (kernelNegative b p (kernelReflect b p u)) (kernelNegative b p (kernelReflect b p v))=
      inner ℂ (kernelNegative b p u) (kernelNegative b p v):=by
  rw [kernel_negative_pair,kernel_negative_pair,kernel_reflect_values,kernel_reflect_values,actual_vector_reflection_pair]

theorem physical_positive_kernel_unitary (b:Bool) (p:ℕ) (u v:Kernel (!b) p):
    inner ℂ (kernelPositive b p (kernelReflect (!b) p u))
      (kernelPositive b p (kernelReflect (!b) p v))=
      inner ℂ (kernelPositive b p u) (kernelPositive b p v):=by
  rw [kernel_positive_pair,kernel_positive_pair,
    kernel_reflect_values,kernel_reflect_values,vector_slash_reflection,vector_slash_reflection,actual_vector_reflection_pair]

end D4FluxActualTransverseReflectionHaar
#print axioms AdS4CFT3.D4FluxActualTransverseReflectionHaar.physical_negative_kernel_unitary
#print axioms AdS4CFT3.D4FluxActualTransverseReflectionHaar.physical_positive_kernel_unitary
