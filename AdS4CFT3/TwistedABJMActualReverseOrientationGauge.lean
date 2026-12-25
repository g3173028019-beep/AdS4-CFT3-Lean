import AdS4CFT3.TwistedABJMActualReverseOrientationCovariance
import AdS4CFT3.TwistedABJMPhysicalAntiunitaryGaugeJacobian

/-! # Exact on-shell determinant and active-spectrum covariance

The reverse coherent transformation is defined on *all*
regular physical roots, not merely those with uniform
orientation. All original log Jacobian entries conjugate
without any node permutation, and both same-node Weyl
products conjugate exactly. Hence the genuine on-shell
gauge factor and the activity criterion are preserved.
-/
noncomputable section
open scoped Classical ComplexConjugate Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

theorem reverse_coherent_tangent(ny:∀a,Y a≠0){r:ℂ}(R:regular Y r):
    tangentEdge (reverseCoherentFlavor Y) (-conj r)=conj (tangentEdge Y r):=by
  rw [actual_slope_orientations _ _ (reverse_coherent_regular ny R) (reverse_coherent_flavor_nonzero ny),
    actual_slope_orientations _ _ R ny]
  unfold fourSlope orientationDifference chiralSlope
  simp only [reverse_coherent_letter,map_add,map_sub,map_div₀,map_one]

theorem reverse_coherent_log_matrix(ny:∀a,Y a≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    (starRingEnd ℂ).mapMatrix (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z))=
      originalLogJacobian (k:ℂ) (reverseCoherentFlavor Y)
        (lowerTuple (reverseCoherentPoint z)) (upperTuple (reverseCoherentPoint z)):=by
  have E(i j:Fin N):tangentEdge (reverseCoherentFlavor Y)
      (upperTuple (reverseCoherentPoint z) j/lowerTuple (reverseCoherentPoint z) i)=
      conj (tangentEdge Y (upperTuple z j/lowerTuple z i)):=by
    rw [reverse_coherent_pair_ratio,reverse_coherent_tangent ny (R.2.2 i j)]
  ext i j
  change conj (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z) i j)=_
  cases i <;>cases j <;>
    simp [originalLogJacobian,edgeJacobian,E,map_add,map_sub,map_sum] <;>
    split_ifs <;>simp_all

theorem reverse_coherent_jacobian_det(ny:∀a,Y a≠0){z:CoeffPoint N}
    (V:OriginalRegularVacuum k τ Y z):
    (originalJacobian k (reverseCoherentTau k τ) (reverseCoherentFlavor Y)
      (lowerTuple (reverseCoherentPoint z)) (upperTuple (reverseCoherentPoint z))).det=
      conj (originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det:=by
  rw [original_on_solutions V.2.2.2,original_on_solutions (reverse_coherent_regular_vacuum ny V).2.2.2]
  rw [RingHom.map_det,reverse_coherent_log_matrix ny z V.2.2.1]

theorem reverse_coherent_physical_gauge_factor(ny:∀a,Y a≠0){z:CoeffPoint N}
    (V:OriginalRegularVacuum k τ Y z):
    physicalGaugeFactor k (reverseCoherentTau k τ) (reverseCoherentFlavor Y) (reverseCoherentPoint z)=
      conj (physicalGaugeFactor k τ Y z):=by
  unfold physicalGaugeFactor
  rw [reverse_coherent_jacobian_det ny V,map_div₀,map_mul]
  change _/(vectorWeyl (fun i=>conj (lowerTuple z i))*vectorWeyl (fun j=> -conj (upperTuple z j)))=_
  have A:=vector_weyl_compensated_conj (ell:=(1:ℂ)) one_ne_zero (lowerTuple z)
  have B:=vector_weyl_compensated_conj (ell:=(-1:ℂ)) (neg_ne_zero.mpr one_ne_zero) (upperTuple z)
  simp only [one_mul] at A
  simp only [neg_one_mul] at B
  rw [A,B]

theorem reverse_coherent_preserves_active(ny:∀a,Y a≠0){z:CoeffPoint N}
    (V:ActiveOriginalVacuum k τ Y z):
    ActiveOriginalVacuum k (reverseCoherentTau k τ) (reverseCoherentFlavor Y) (reverseCoherentPoint z):=by
  have A:=reverse_coherent_regular_vacuum ny V.1
  have D:(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det≠0:=by
    intro E
    apply V.2
    simp [handleElement,E]
  have DX:(originalJacobian k (reverseCoherentTau k τ) (reverseCoherentFlavor Y)
      (lowerTuple (reverseCoherentPoint z)) (upperTuple (reverseCoherentPoint z))).det≠0:=by
    rw [reverse_coherent_jacobian_det ny V.1]
    exact (map_ne_zero _).mpr D
  refine ⟨A,?_⟩
  have R:=A.2.2.1
  unfold handleElement
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ DX)) (actual_chiralNumerator_nonzero R))
    (pow_ne_zero _ (genuine_full_denominator_nonzero A.1 A.2.1 R))

#print axioms reverse_coherent_preserves_active
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
