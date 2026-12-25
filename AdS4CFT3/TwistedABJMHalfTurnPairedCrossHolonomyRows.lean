import AdS4CFT3.TwistedABJMHalfTurnPairedInversionGauge
/-! # Half-turn paired Bethe symmetry between topological holonomies

The paired physical symmetry extends to every positive level,
not just even levels: for c^k=τ⁻¹ its image satisfies the
actual original equations at τ' = (-1)^k τ. For odd k this
relates different holonomies, rather than cancelling within
the same signed index. The reverse transform uses -c, whose
kth power is exactly (τ')⁻¹, so the two true active
spectra are in bijection. The unsquared original gauge factor
is preserved, since on solutions the logarithmic Jacobian
uses k and the matter tangents but not τ. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{τ c a b:ℂ}

def halfTurnHolonomy(k:ℕ)(τ:ℂ):ℂ:=(-1)^k*τ

theorem half_turn_holonomy_nonzero(nt:τ≠0):halfTurnHolonomy k τ≠0:=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nt

theorem half_turn_holonomy_twice(k:ℕ)(τ:ℂ):halfTurnHolonomy k (halfTurnHolonomy k τ)=τ:=by
  unfold halfTurnHolonomy
  rw [←mul_assoc,←mul_pow]
  norm_num

theorem half_turn_holonomy_negative_compensation (nt:τ≠0)(C:c^k=τ⁻¹):
    (-c)^k=(halfTurnHolonomy k τ)⁻¹:=by
  unfold halfTurnHolonomy
  rw [neg_eq_neg_one_mul c,mul_pow,C,_root_.mul_inv_rev,←inv_pow,inv_neg,inv_one,mul_comm]

theorem half_turn_cross_holonomy_solution (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (z:CoeffPoint N)(R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))
    (S:solutions k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)):
    solutions k (halfTurnHolonomy k τ) (halfTurnFlavor a b) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z)):=by
  let Y:=halfTurnFlavor a b
  let x:=lowerTuple z
  let y:=upperTuple z
  have M(i j:Fin N):matter Y (upperTuple (halfTurnPairedInversionPoint c z) j/lowerTuple (halfTurnPairedInversionPoint c z) i)=
      (matter Y (y i/x j))⁻¹:=by
    rw [half_turn_paired_inversion_ratio nc z i j (R.1 j) (R.2.1 i)]
    exact half_turn_flavor_matter_neg ha hb _
  constructor
  · intro i
    unfold lowRow
    change (lowerTuple (halfTurnPairedInversionPoint c z) i)^k*
      (∏j:Fin N,matter Y (upperTuple (halfTurnPairedInversionPoint c z) j/lowerTuple (halfTurnPairedInversionPoint c z) i))=1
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
    change halfTurnHolonomy k τ*((upperTuple (halfTurnPairedInversionPoint c z) j)^k*
      (∏i:Fin N,matter Y (upperTuple (halfTurnPairedInversionPoint c z) j/lowerTuple (halfTurnPairedInversionPoint c z) i)))=1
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

theorem half_turn_cross_holonomy_regular_vacuum (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    {z:CoeffPoint N}(V:OriginalRegularVacuum k τ (halfTurnFlavor a b) z):
    OriginalRegularVacuum k (halfTurnHolonomy k τ) (halfTurnFlavor a b) (halfTurnPairedInversionPoint c z):=by
  refine ⟨half_turn_reciprocal_scale_injective nc _ V.2.2.1.2.1 V.2.1,
    half_turn_reciprocal_scale_injective (neg_ne_zero.mpr nc) _ V.2.2.1.1 V.1,
    half_turn_paired_inversion_regular ha hb nc z V.2.2.1,
    half_turn_cross_holonomy_solution ha hb nc nt C z V.2.2.1 V.2.2.2⟩

theorem half_turn_cross_holonomy_originalJacobian_det (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (z:CoeffPoint N)(R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))
    (S:solutions k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)):
    (originalJacobian k (halfTurnHolonomy k τ) (halfTurnFlavor a b) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z))).det=
      (originalJacobian k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)).det:=by
  rw [original_on_solutions (half_turn_cross_holonomy_solution ha hb nc nt C z R S),original_on_solutions S,
    half_turn_paired_inversion_logJacobian_matrix ha hb nc k z R,Matrix.det_submatrix_equiv_self]

theorem half_turn_cross_holonomy_physicalGaugeFactor (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (z:CoeffPoint N)(R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))
    (S:solutions k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)):
    physicalGaugeFactor k (halfTurnHolonomy k τ) (halfTurnFlavor a b) (halfTurnPairedInversionPoint c z)=
      physicalGaugeFactor k τ (halfTurnFlavor a b) z:=by
  unfold physicalGaugeFactor
  rw [half_turn_cross_holonomy_originalJacobian_det ha hb nc nt C z R S]
  change _/(vectorWeyl (fun i=>c/upperTuple z i)*vectorWeyl (fun j=>-c/lowerTuple z j))=_
  rw [half_turn_vectorWeyl_reciprocal_scale nc _ R.2.1,
    half_turn_vectorWeyl_reciprocal_scale (neg_ne_zero.mpr nc) _ R.1,mul_comm (vectorWeyl (upperTuple z))]

theorem half_turn_cross_holonomy_active (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    {z:CoeffPoint N}(V:ActiveOriginalVacuum k τ (halfTurnFlavor a b) z):
    ActiveOriginalVacuum k (halfTurnHolonomy k τ) (halfTurnFlavor a b) (halfTurnPairedInversionPoint c z):=by
  have A:=half_turn_cross_holonomy_regular_vacuum ha hb nc nt C V.1
  have R:=A.2.2.1
  have D:(originalJacobian k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)).det≠0:=by
    intro E;apply V.2;simp [handleElement,E]
  have DX:(originalJacobian k (halfTurnHolonomy k τ) (halfTurnFlavor a b) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z))).det≠0:=by
    rw [half_turn_cross_holonomy_originalJacobian_det ha hb nc nt C z V.1.2.2.1 V.1.2.2.2]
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

theorem half_turn_cross_holonomy_reverse_point (nc:c≠0)(z:CoeffPoint N)
    (nx:∀i,lowerTuple z i≠0)(ny:∀j,upperTuple z j≠0):
    halfTurnPairedInversionPoint (-c) (halfTurnPairedInversionPoint c z)=z:=by
  funext u
  cases u with
  | inl i =>
    change -c/(-c/lowerTuple z i)=lowerTuple z i
    field_simp [nc,nx i] <;>ring
  | inr j =>
    change -(-c)/(c/upperTuple z j)=upperTuple z j
    field_simp [nc,ny j] <;>ring

#print axioms half_turn_cross_holonomy_solution
#print axioms half_turn_cross_holonomy_physicalGaugeFactor
#print axioms half_turn_cross_holonomy_active
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
