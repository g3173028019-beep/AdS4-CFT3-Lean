import AdS4CFT3.TwistedABJMPhysicalAntiunitaryUnitTau
import AdS4CFT3.TwistedABJMQuotientGaugeFactor
/-! # Conjugate physical gauge factor for the compensated antiunitary exchange

The true four-flavor logarithmic edge slope changes to
minus its conjugate under reciprocal conjugate reflection.
Exchanging both gauge nodes then conjugates the full
microscopic on-shell Jacobian and simultaneously permutes
rows and columns, so no determinant sign remains.
The common compensating dilation cancels the entire
same-node Weyl ratio product. Consequently the physical
gauge factor G, and nonsingularity of the actual handle,
are exactly conjugation covariant for any unit τ. -/
noncomputable section
open scoped Classical ComplexConjugate Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N:ℕ}

def antiNodeExchange(N:ℕ):CoeffIndex N≃CoeffIndex N:=Equiv.sumComm _ _

theorem compensated_anti_tangent {ell:ℂ}(nell:ell≠0){Y:Flavors}(u:∀a,‖Y a‖=1)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(i j:Fin N):
    tangentEdge Y (upperTuple (compensatedAntiPoint ell z) j/lowerTuple (compensatedAntiPoint ell z) i)=
      -conj (tangentEdge Y (upperTuple z i/lowerTuple z j)):=by
  rw [compensated_anti_ratio nell z i j (R.1 j) (R.2.1 i)]
  exact actual_edge_radial_reflection Y _ u (div_ne_zero (R.2.1 i) (R.1 j)) (R.2.2 j i)
    (radial_reflection_regular Y u (div_ne_zero (R.2.1 i) (R.1 j)) (R.2.2 j i))

theorem compensated_anti_log_jacobian_matrix {ell:ℂ}(nell:ell≠0)(k:ℂ){Y:Flavors}(u:∀a,‖Y a‖=1)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(realK:conj k=k):
    (starRingEnd ℂ).mapMatrix (originalLogJacobian k Y (lowerTuple z) (upperTuple z))=
      (originalLogJacobian k Y (lowerTuple (compensatedAntiPoint ell z)) (upperTuple (compensatedAntiPoint ell z))).submatrix
        (antiNodeExchange N) (antiNodeExchange N):=by
  ext i j
  change conj (originalLogJacobian k Y (lowerTuple z) (upperTuple z) i j)=
    originalLogJacobian k Y (lowerTuple (compensatedAntiPoint ell z)) (upperTuple (compensatedAntiPoint ell z))
      (antiNodeExchange N i) (antiNodeExchange N j)
  cases i <;>cases j <;>
    simp [originalLogJacobian,edgeJacobian,antiNodeExchange,compensated_anti_tangent nell u z R,
      map_add,map_sub,map_sum,realK,sum_neg_distrib] <;>
    split_ifs <;>simp_all <;>ring

theorem compensated_anti_original_jacobian_det {k:ℕ}{τ ell:ℂ}(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    {Y:Flavors}(u:∀a,‖Y a‖=1)(B:balanced Y)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    (originalJacobian k τ Y (lowerTuple (compensatedAntiPoint ell z)) (upperTuple (compensatedAntiPoint ell z))).det=
      conj (originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det:=by
  rw [original_on_solutions S,original_on_solutions (compensated_anti_solutions T nell L u B z R S)]
  have E:=compensated_anti_log_jacobian_matrix nell (k:ℂ) u z R (by simp)
  rw [RingHom.map_det,E,Matrix.det_submatrix_equiv_self]

theorem vector_weyl_compensated_conj {ell:ℂ}(nell:ell≠0)(x:Fin N→ℂ):
    vectorWeyl (fun i=>ell*conj (x i))=conj (vectorWeyl x):=by
  unfold vectorWeyl
  simp only [map_prod]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  unfold vectorEntry
  split_ifs
  · rw [map_one]
  · rw [mul_div_mul_left _ _ nell,map_sub,map_one,map_div₀]

theorem compensated_anti_physical_gauge_factor {k:ℕ}{τ ell:ℂ}(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    {Y:Flavors}(u:∀a,‖Y a‖=1)(B:balanced Y)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    physicalGaugeFactor k τ Y (compensatedAntiPoint ell z)=conj (physicalGaugeFactor k τ Y z):=by
  unfold physicalGaugeFactor
  rw [compensated_anti_original_jacobian_det T nell L u B z R S,map_div₀,map_mul]
  change _/(vectorWeyl (fun i=>ell*conj (upperTuple z i))*vectorWeyl (fun j=>ell*conj (lowerTuple z j)))=_
  rw [vector_weyl_compensated_conj nell,vector_weyl_compensated_conj nell,mul_comm (conj (vectorWeyl (upperTuple z))) _]

theorem compensated_anti_preserves_active {k:ℕ}{τ ell:ℂ}(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    {Y:Flavors}(u:∀a,‖Y a‖=1)(B:balanced Y){z:CoeffPoint N}(V:ActiveOriginalVacuum k τ Y z):
    ActiveOriginalVacuum k τ Y (compensatedAntiPoint ell z):=by
  have A:=compensated_anti_regular_vacuum T nell L u B V.1
  refine ⟨A,?_⟩
  have D:(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det≠0:=by
    intro E
    apply V.2
    simp [handleElement,E]
  have R:=A.2.2.1
  have DX:(originalJacobian k τ Y (lowerTuple (compensatedAntiPoint ell z)) (upperTuple (compensatedAntiPoint ell z))).det≠0:=by
    rw [compensated_anti_original_jacobian_det T nell L u B z V.1.2.2.1 V.1.2.2.2]
    exact (map_ne_zero _).mpr D
  have C:cartanWeight (lowerTuple (compensatedAntiPoint ell z)) (upperTuple (compensatedAntiPoint ell z))≠0:=by
    unfold cartanWeight
    exact prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (mul_ne_zero (R.1 i) (R.2.1 i)))
  have W1:=Star.OddChain.vector_weyl_nonzero_of_distinct _ A.1 R.1
  have W2:=Star.OddChain.vector_weyl_nonzero_of_distinct _ A.2.1 R.2.1
  unfold handleElement fullDenominator
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero 2 DX))
      (actual_chiralNumerator_nonzero R))
    (pow_ne_zero 2 (mul_ne_zero C (mul_ne_zero W1 W2)))

#print axioms compensated_anti_original_jacobian_det
#print axioms compensated_anti_physical_gauge_factor
#print axioms compensated_anti_preserves_active
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
