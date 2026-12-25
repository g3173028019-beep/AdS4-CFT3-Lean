import AdS4CFT3.TwistedABJMCharacteristicJacobian
import AdS4CFT3.TwistedABJMQuotientLocalContinuation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
/-! # Actual smooth physical root labels near a regular quotient point
At every Weyl-distinct root point, the exact deleted-root determinant
identity shows that the derivative of the original characteristic
coefficient map is invertible. The local inverse provides a smooth
labeling of roots near the physical quotient point, without a global
ordering convention or branch cut. This furnishes actual local
original Cartan branches from the symmetric implicit-function chart. -/
noncomputable section
open scoped Classical Matrix Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix
variable {N:ℕ}

theorem deleted_root_nonzero_of_distinct {z:CoeffPoint N}
    (X:Function.Injective (lowerTuple z))(Y:Function.Injective (upperTuple z))(u:CoeffIndex N):
    deletedRootProduct z u≠0:=by
  rcases u with i|j
  · apply prod_ne_zero_iff.mpr
    intro m hm
    exact sub_ne_zero.mpr (fun e=>(mem_erase.mp hm).1 (X e.symm))
  · apply prod_ne_zero_iff.mpr
    intro m hm
    exact sub_ne_zero.mpr (fun e=>(mem_erase.mp hm).1 (Y e.symm))

theorem coefficientJacobian_nonzero_of_distinct {z:CoeffPoint N}
    (X:Function.Injective (lowerTuple z))(Y:Function.Injective (upperTuple z)):
    (coefficientJacobian z).det≠0:=by
  intro h
  have T:=exact_characteristic_jacobian_product z
  rw [h,mul_zero] at T
  exact (prod_ne_zero_iff.mpr (fun u _=>deleted_root_nonzero_of_distinct X Y u)) T.symm

theorem coefficient_derivative_invertible {z:CoeffPoint N}
    (X:Function.Injective (lowerTuple z))(Y:Function.Injective (upperTuple z)):
    (fderiv ℂ coefficientMap z).IsInvertible:=by
  let L:=fderiv ℂ coefficientMap z
  have M:Function.Injective (coefficientJacobian z).mulVec:=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((coefficientJacobian z).isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr (coefficientJacobian_nonzero_of_distinct X Y)))
  have inj:Function.Injective L.toLinearMap:=by
    intro a b E
    apply M
    unfold coefficientJacobian
    rw [derivativeMatrix_action,derivativeMatrix_action]
    exact E
  exact ⟨(L.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv,rfl⟩

theorem local_physical_root_chart {z:CoeffPoint N}
    (X:Function.Injective (lowerTuple z))(Y:Function.Injective (upperTuple z)):
    ∃G:CoeffPoint N→CoeffPoint N,G (coefficientMap z)=z∧
      ContDiffAt ℂ 2 G (coefficientMap z)∧
      (∀ᶠc in 𝓝 (coefficientMap z),coefficientMap (G c)=c)∧
      (∀ᶠw in 𝓝 z,G (coefficientMap w)=w):=by
  obtain ⟨e,E⟩:=coefficient_derivative_invertible X Y
  have S:ContDiffAt ℂ 2 coefficientMap z:=(coefficient_map_contDiff N).contDiffAt
  have D:HasFDerivAt coefficientMap (e:CoeffPoint N→L[ℂ]CoeffPoint N) z:=by
    rw [E]
    exact (S.differentiableAt (by norm_num)).hasFDerivAt
  have strict:=S.hasStrictFDerivAt D (by norm_num)
  let G:=S.localInverse D (by norm_num)
  exact ⟨G,S.localInverse_apply_image D (by norm_num),S.to_localInverse D (by norm_num),
    strict.eventually_right_inverse,strict.eventually_left_inverse⟩

#print axioms local_physical_root_chart
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
