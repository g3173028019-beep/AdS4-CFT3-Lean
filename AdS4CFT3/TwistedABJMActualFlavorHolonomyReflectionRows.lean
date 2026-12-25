import AdS4CFT3.TwistedABJMActualFlavorHalfTurnReflection
/-! # Genuine original regular and active roots under joint reflection

For arbitrary nonzero balanced Y and τ, let Y' be the true
flavor reflection and τ'=(-1)^kτ. The map (x,y)↦(c/y,-c/x),
c^k=τ⁻¹, now transports the original equations and actual
log Jacobian to these new data, with the unchanged unsquared
determinant and unchanged vector Weyl products. This is
exactly the same geometric transform whose paired fixed
locus was studied earlier, but no flavor equality hypothesis
is necessary. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{Y:Flavors}{τ c:ℂ}

theorem joint_half_turn_regular(ny:∀a,Y a≠0)(nc:c≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    configurationRegular (halfTurnFlavorReflection Y) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z)):=by
  refine ⟨fun i=>div_ne_zero nc (R.2.1 i),fun j=>div_ne_zero (neg_ne_zero.mpr nc) (R.1 j),?_⟩
  intro i j
  rw [half_turn_paired_inversion_ratio nc z i j (R.1 j) (R.2.1 i)]
  exact half_turn_reflected_regular ny (R.2.2 j i)

theorem joint_half_turn_solution(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    solutions k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y)
      (lowerTuple (halfTurnPairedInversionPoint c z)) (upperTuple (halfTurnPairedInversionPoint c z)):=by
  let x:=lowerTuple z
  let y:=upperTuple z
  have M(i j:Fin N):matter (halfTurnFlavorReflection Y) (upperTuple (halfTurnPairedInversionPoint c z) j/lowerTuple (halfTurnPairedInversionPoint c z) i)=
      (matter Y (y i/x j))⁻¹:=by
    rw [half_turn_paired_inversion_ratio nc z i j (R.1 j) (R.2.1 i)]
    exact half_turn_reflected_matter ny _
  constructor
  · intro i
    unfold lowRow
    simp_rw [M]
    simp only [half_turn_paired_inversion_lower,div_pow,prod_inv_distrib,C]
    change τ⁻¹/(y i)^k*(∏j:Fin N,matter Y (y i/x j))⁻¹=1
    have E:=congrArg (fun t:ℂ=>t⁻¹) (S.2 i)
    simp only [highRow,_root_.mul_inv_rev,inv_one] at E
    change (∏j:Fin N,matter Y (y i/x j))⁻¹*((y i)^k)⁻¹*τ⁻¹=1 at E
    calc
      _=(∏j:Fin N,matter Y (y i/x j))⁻¹*((y i)^k)⁻¹*τ⁻¹:=by rw [div_eq_mul_inv];ring
      _=1:=E
  · intro j
    unfold highRow
    simp_rw [M]
    simp only [half_turn_paired_inversion_upper,div_pow,prod_inv_distrib,halfTurnHolonomy]
    have CN:(-c)^k=(-1)^k*τ⁻¹:=by rw [neg_eq_neg_one_mul c,mul_pow,C]
    rw [CN]
    have E:=congrArg (fun t:ℂ=>t⁻¹) (S.1 j)
    simp only [lowRow,_root_.mul_inv_rev,inv_one] at E
    change (∏i:Fin N,matter Y (y i/x j))⁻¹*((x j)^k)⁻¹=1 at E
    have F:(-1:ℂ)^k*(-1)^k=1:=by rw [←mul_pow];norm_num
    calc
      _=((-1:ℂ)^k*(-1)^k)*(τ*τ⁻¹)*((∏i:Fin N,matter Y (y i/x j))⁻¹*((x j)^k)⁻¹):=by
        simp only [div_eq_mul_inv];ring
      _=1:=by rw [F,mul_inv_cancel₀ nt,E,mul_one,mul_one]

theorem joint_half_turn_regular_vacuum(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    {z:CoeffPoint N}(V:OriginalRegularVacuum k τ Y z):
    OriginalRegularVacuum k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y) (halfTurnPairedInversionPoint c z):=by
  refine ⟨half_turn_reciprocal_scale_injective nc _ V.2.2.1.2.1 V.2.1,
    half_turn_reciprocal_scale_injective (neg_ne_zero.mpr nc) _ V.2.2.1.1 V.1,
    joint_half_turn_regular ny nc z V.2.2.1,
    joint_half_turn_solution ny nc nt C z V.2.2.1 V.2.2.2⟩

theorem joint_half_turn_tangent(ny:∀a,Y a≠0)(nc:c≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(i j:Fin N):
    tangentEdge (halfTurnFlavorReflection Y) (upperTuple (halfTurnPairedInversionPoint c z) j/lowerTuple (halfTurnPairedInversionPoint c z) i)=
      -tangentEdge Y (upperTuple z i/lowerTuple z j):=by
  rw [half_turn_paired_inversion_ratio nc z i j (R.1 j) (R.2.1 i)]
  exact half_turn_reflected_tangent ny (R.2.2 j i)

theorem joint_half_turn_logJacobian_matrix(ny:∀a,Y a≠0)(nc:c≠0)(q:ℂ)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    originalLogJacobian q Y (lowerTuple z) (upperTuple z)=
      (originalLogJacobian q (halfTurnFlavorReflection Y) (lowerTuple (halfTurnPairedInversionPoint c z))
        (upperTuple (halfTurnPairedInversionPoint c z))).submatrix (antiNodeExchange N) (antiNodeExchange N):=by
  ext i j
  change originalLogJacobian q Y (lowerTuple z) (upperTuple z) i j=
    originalLogJacobian q (halfTurnFlavorReflection Y) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z)) (antiNodeExchange N i) (antiNodeExchange N j)
  cases i <;>cases j <;>
    simp [originalLogJacobian,edgeJacobian,antiNodeExchange,joint_half_turn_tangent ny nc z R,sum_neg_distrib] <;>
    split_ifs <;>simp_all <;>ring

theorem joint_half_turn_originalJacobian_det(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    (originalJacobian k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z))).det=
      (originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det:=by
  rw [original_on_solutions (joint_half_turn_solution ny nc nt C z R S),original_on_solutions S,
    joint_half_turn_logJacobian_matrix ny nc k z R,Matrix.det_submatrix_equiv_self]

theorem joint_half_turn_physicalGaugeFactor(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    physicalGaugeFactor k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y) (halfTurnPairedInversionPoint c z)=
      physicalGaugeFactor k τ Y z:=by
  unfold physicalGaugeFactor
  rw [joint_half_turn_originalJacobian_det ny nc nt C z R S]
  change _/(vectorWeyl (fun i=>c/upperTuple z i)*vectorWeyl (fun j=>-c/lowerTuple z j))=_
  rw [half_turn_vectorWeyl_reciprocal_scale nc _ R.2.1,
    half_turn_vectorWeyl_reciprocal_scale (neg_ne_zero.mpr nc) _ R.1,mul_comm (vectorWeyl (upperTuple z))]

theorem joint_half_turn_active(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    {z:CoeffPoint N}(V:ActiveOriginalVacuum k τ Y z):
    ActiveOriginalVacuum k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y) (halfTurnPairedInversionPoint c z):=by
  have A:=joint_half_turn_regular_vacuum ny nc nt C V.1
  have R:=A.2.2.1
  have D:(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det≠0:=by
    intro E;apply V.2;simp [handleElement,E]
  have DX:(originalJacobian k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z))).det≠0:=by
    rw [joint_half_turn_originalJacobian_det ny nc nt C z V.1.2.2.1 V.1.2.2.2]
    exact D
  have W1:=Star.OddChain.vector_weyl_nonzero_of_distinct _ A.1 R.1
  have W2:=Star.OddChain.vector_weyl_nonzero_of_distinct _ A.2.1 R.2.1
  have C0:cartanWeight (lowerTuple (halfTurnPairedInversionPoint c z)) (upperTuple (halfTurnPairedInversionPoint c z))≠0:=by
    unfold cartanWeight
    exact prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (mul_ne_zero (R.1 i) (R.2.1 i)))
  refine ⟨A,?_⟩
  unfold handleElement fullDenominator
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero 2 DX))
      (actual_chiralNumerator_nonzero R))
    (pow_ne_zero 2 (mul_ne_zero C0 (mul_ne_zero W1 W2)))

#print axioms joint_half_turn_solution
#print axioms joint_half_turn_physicalGaugeFactor
#print axioms joint_half_turn_active
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
