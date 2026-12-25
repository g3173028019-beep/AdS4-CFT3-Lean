import AdS4CFT3.D4FluxActualTransverseReflectionHaar
import AdS4CFT3.D4FluxActualTransverseSpinOppositeCharge

/-! # True unitary reflection of both physical transverse lens branches

The verified Cartesian transverse reflection becomes an actual
linear unitary operation in the two signed genuine Haar images.
The already constructed deck-sector equivalence is the genuine
physical reflection, through the actual charged kernel inclusion
and actual coexact source. Therefore it preserves the actual
Hermitian inner product on both full lens Haar layers at m and
−m, not just equal angular multiplicities.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTransverseLensReflectionIsometry
open D4FluxActualTransverseSpinOppositeCharge
  (kernelReflect chargedKernelEquiv chargedKernelReflect actualSelectedReflect signedLensRepEquiv actualSignedTransverseReflection)
open D4FluxActualTransverseReflectionHaar (kernelNegative kernelPositive physical_negative_kernel_unitary physical_positive_kernel_unitary)
open D4FluxActualTransverseDeckTangencyRank (chargedKernel)
open D4FluxActualTransverseHaarDeckRank (actualKernel negativeLensRep positiveLensRep lensTransverse)
open D4FluxActualTransverseRankFromScalarFischer (Kernel)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem reflected_actual_kernel (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ)
    (u:chargedKernel b p k hk m):
    actualKernel b p k hk (-m) (chargedKernelReflect b p k hk m u)=
      kernelReflect b p (actualKernel b p k hk m u):=by
  have E:chargedKernelEquiv b p k hk (-m) (chargedKernelReflect b p k hk m u)=
      actualSelectedReflect b p k hk m (chargedKernelEquiv b p k hk m u):=by
    unfold chargedKernelReflect
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val E

theorem negative_rep_kernel (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ)
    (u:chargedKernel b p k hk m):
    negativeLensRep b p k hk m u=kernelNegative b p (actualKernel b p k hk m u):=rfl

theorem positive_rep_kernel (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ)
    (u:chargedKernel (!b) p k hk m):
    positiveLensRep b p k hk m u=kernelPositive b p (actualKernel (!b) p k hk m u):=rfl

theorem actual_negative_lens_inner (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ)
    (u v:chargedKernel b p k hk m):
    inner ℂ (negativeLensRep b p k hk (-m) (chargedKernelReflect b p k hk m u))
      (negativeLensRep b p k hk (-m) (chargedKernelReflect b p k hk m v))=
      inner ℂ (negativeLensRep b p k hk m u) (negativeLensRep b p k hk m v):=by
  simp only [negative_rep_kernel,reflected_actual_kernel]
  exact physical_negative_kernel_unitary b p _ _

theorem actual_positive_lens_inner (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ)
    (u v:chargedKernel (!b) p k hk m):
    inner ℂ (positiveLensRep b p k hk (-m) (chargedKernelReflect (!b) p k hk m u))
      (positiveLensRep b p k hk (-m) (chargedKernelReflect (!b) p k hk m v))=
      inner ℂ (positiveLensRep b p k hk m u) (positiveLensRep b p k hk m v):=by
  simp only [positive_rep_kernel,reflected_actual_kernel]
  exact physical_positive_kernel_unitary b p _ _

theorem actual_reflection_on_rep (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (sgn:Bool)
    (u:chargedKernel (if sgn then !b else b) p k hk m):
    actualSignedTransverseReflection b p k hk m sgn (signedLensRepEquiv b p k hk m sgn u)=
      signedLensRepEquiv b p k hk (-m) sgn (chargedKernelReflect (if sgn then !b else b) p k hk m u):=by
  unfold actualSignedTransverseReflection
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem actual_signed_transverse_lens_unitary (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (sgn:Bool)
    (u v:lensTransverse b p k hk m sgn):
    inner ℂ (actualSignedTransverseReflection b p k hk m sgn u)
      (actualSignedTransverseReflection b p k hk m sgn v)=inner ℂ u v:=by
  obtain ⟨x,rfl⟩:=(signedLensRepEquiv b p k hk m sgn).surjective u
  obtain ⟨y,rfl⟩:=(signedLensRepEquiv b p k hk m sgn).surjective v
  rw [actual_reflection_on_rep,actual_reflection_on_rep]
  cases sgn
  · exact actual_negative_lens_inner b p k hk m x y
  · exact actual_positive_lens_inner b p k hk m x y

end D4FluxActualTransverseLensReflectionIsometry
#print axioms AdS4CFT3.D4FluxActualTransverseLensReflectionIsometry.actual_signed_transverse_lens_unitary
