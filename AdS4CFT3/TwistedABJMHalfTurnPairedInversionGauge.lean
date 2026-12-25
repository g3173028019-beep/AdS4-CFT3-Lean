import AdS4CFT3.TwistedABJMHalfTurnPairedInversionRows
/-! # Actual Jacobian, vector Weyl factor and active-orbit permutation

At paired flavors, the true logarithmic tangent satisfies
η(-r)=-η(r) because the two actual normalized numerator
and denominator letters are exchanged. Together with the
transpose of the ratio matrix under paired inversion, this
conjugates the full original log Jacobian by the simultaneous
exchange of gauge node rows and columns. No determinant
orientation sign remains. The physical gauge factor uses
the actual UNSQUARED determinant; both vector Weyl products
are unchanged under inversion, since pair orientation
is simply exchanged. Actual active nonzero handles are
preserved via regular matter and vector factors. The transform
matches independent Weyl permutations and its fourth power
is identity; hence it genuinely permutes the entire finite
active orbit spectrum, not just a chosen asymptotic branch. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{τ c a b:ℂ}

theorem half_turn_flavor_tangent_neg (ha:a≠0)(hb:b≠0)(r:ℂ)(R:regular (halfTurnFlavor a b) r):
    tangentEdge (halfTurnFlavor a b) (-r)= -tangentEdge (halfTurnFlavor a b) r:=by
  rw [actual_slope_orientations _ _ (half_turn_flavor_regular_neg ha hb R) (half_turn_flavor_nonzero ha hb),
    actual_slope_orientations _ _ R (half_turn_flavor_nonzero ha hb)]
  unfold fourSlope orientationDifference normalizedLetter
  simp [halfTurnFlavor,div_eq_mul_inv,mul_comm,neg_mul,mul_neg]
  ring

theorem half_turn_paired_inversion_tangent (ha:a≠0)(hb:b≠0)(nc:c≠0)(z:CoeffPoint N)
    (R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))(i j:Fin N):
    tangentEdge (halfTurnFlavor a b) (upperTuple (halfTurnPairedInversionPoint c z) j/
      lowerTuple (halfTurnPairedInversionPoint c z) i)=
      -tangentEdge (halfTurnFlavor a b) (upperTuple z i/lowerTuple z j):=by
  rw [half_turn_paired_inversion_ratio nc z i j (R.1 j) (R.2.1 i)]
  exact half_turn_flavor_tangent_neg ha hb _ (R.2.2 j i)

theorem half_turn_paired_inversion_logJacobian_matrix (ha:a≠0)(hb:b≠0)(nc:c≠0)(q:ℂ)(z:CoeffPoint N)
    (R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)):
    originalLogJacobian q (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)=
      (originalLogJacobian q (halfTurnFlavor a b) (lowerTuple (halfTurnPairedInversionPoint c z))
        (upperTuple (halfTurnPairedInversionPoint c z))).submatrix (antiNodeExchange N) (antiNodeExchange N):=by
  ext i j
  change originalLogJacobian q (halfTurnFlavor a b) (lowerTuple z) (upperTuple z) i j=
    originalLogJacobian q (halfTurnFlavor a b) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z)) (antiNodeExchange N i) (antiNodeExchange N j)
  cases i <;>cases j <;>
    simp [originalLogJacobian,edgeJacobian,antiNodeExchange,half_turn_paired_inversion_tangent ha hb nc z R,sum_neg_distrib] <;>
    split_ifs <;>simp_all <;>ring

theorem half_turn_paired_inversion_originalJacobian_det (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (z:CoeffPoint N)(R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))
    (S:solutions k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)):
    (originalJacobian k τ (halfTurnFlavor a b) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z))).det=
      (originalJacobian k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)).det:=by
  rw [original_on_solutions (half_turn_paired_inversion_solution ha hb nc nt C Ek z R S),original_on_solutions S]
  rw [half_turn_paired_inversion_logJacobian_matrix ha hb nc k z R,Matrix.det_submatrix_equiv_self]

theorem half_turn_vectorWeyl_reciprocal_scale (nc:c≠0)(x:Fin N→ℂ)(R:∀i,x i≠0):
    vectorWeyl (fun i=>c/x i)=vectorWeyl x:=by
  unfold vectorWeyl
  have E(i j:Fin N):vectorEntry (fun i=>c/x i) i j=vectorEntry x j i:=by
    unfold vectorEntry
    by_cases H:i=j
    · subst j;simp
    · have H':j≠i:=Ne.symm H
      simp only [if_neg H,if_neg H']
      have F:(c/x j)/(c/x i)=x i/x j:=by field_simp [nc,R i,R j]
      have G:(c/x i)/(c/x j)=x j/x i:=by field_simp [nc,R i,R j]
      first | rw [F] | rw [G]
  simp_rw [E]
  exact Finset.prod_comm

theorem half_turn_paired_inversion_physicalGaugeFactor (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (z:CoeffPoint N)(R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))
    (S:solutions k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)):
    physicalGaugeFactor k τ (halfTurnFlavor a b) (halfTurnPairedInversionPoint c z)=physicalGaugeFactor k τ (halfTurnFlavor a b) z:=by
  unfold physicalGaugeFactor
  rw [half_turn_paired_inversion_originalJacobian_det ha hb nc nt C Ek z R S]
  change _/(vectorWeyl (fun i=>c/upperTuple z i)*vectorWeyl (fun j=>-c/lowerTuple z j))=_
  rw [half_turn_vectorWeyl_reciprocal_scale nc _ R.2.1,
    half_turn_vectorWeyl_reciprocal_scale (neg_ne_zero.mpr nc) _ R.1,mul_comm (vectorWeyl (upperTuple z))]

theorem half_turn_paired_inversion_active (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    {z:CoeffPoint N}(V:ActiveOriginalVacuum k τ (halfTurnFlavor a b) z):
    ActiveOriginalVacuum k τ (halfTurnFlavor a b) (halfTurnPairedInversionPoint c z):=by
  have A:=half_turn_paired_inversion_regular_vacuum ha hb nc nt C Ek V.1
  have R:=A.2.2.1
  have D:(originalJacobian k τ (halfTurnFlavor a b) (lowerTuple z) (upperTuple z)).det≠0:=by
    intro E;apply V.2;simp [handleElement,E]
  have DX:(originalJacobian k τ (halfTurnFlavor a b) (lowerTuple (halfTurnPairedInversionPoint c z))
      (upperTuple (halfTurnPairedInversionPoint c z))).det≠0:=by
    rw [half_turn_paired_inversion_originalJacobian_det ha hb nc nt C Ek z V.1.2.2.1 V.1.2.2.2]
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

def halfTurnPairedInversionActiveRoot(ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (z:ActiveOriginalPoint N k τ (halfTurnFlavor a b)):ActiveOriginalPoint N k τ (halfTurnFlavor a b):=
  ⟨halfTurnPairedInversionPoint c z.val,half_turn_paired_inversion_active ha hb nc nt C Ek z.property⟩

theorem half_turn_paired_inversion_weyl(c:ℂ){z w:CoeffPoint N}(W:WeylEquivalent z w):
    WeylEquivalent (halfTurnPairedInversionPoint c z) (halfTurnPairedInversionPoint c w):=by
  obtain ⟨ex,ey,X,Z⟩:=W
  refine ⟨ey,ex,?_,?_⟩
  · funext i
    rw [half_turn_paired_inversion_lower,Function.comp_apply,half_turn_paired_inversion_lower,Z,Function.comp_apply]
  · funext j
    rw [half_turn_paired_inversion_upper,Function.comp_apply,half_turn_paired_inversion_upper,X,Function.comp_apply]

def halfTurnPairedInversionOrbit(ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k):
    Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))→Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b)):=
  Quotient.map (halfTurnPairedInversionActiveRoot ha hb nc nt C Ek) (fun z w E=>
    (activeWeylSetoid_is_original_permutation _ _).mpr
      (half_turn_paired_inversion_weyl c ((activeWeylSetoid_is_original_permutation z w).mp E)))

theorem half_turn_paired_inversion_orbit_square (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (o:Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))):
    halfTurnPairedInversionOrbit ha hb nc nt C Ek (halfTurnPairedInversionOrbit ha hb nc nt C Ek o)=
      actualCenterOrbit (c:=-1) (neg_ne_zero.mpr one_ne_zero) (by rw [Ek.neg_pow,one_pow]) o:=by
  refine Quotient.inductionOn o ?_
  intro z
  change Quotient.mk _ (halfTurnPairedInversionActiveRoot ha hb nc nt C Ek
      (halfTurnPairedInversionActiveRoot ha hb nc nt C Ek z))=
    Quotient.mk _ (actualCenterActiveRoot (c:=-1) _ _ z)
  apply congrArg (Quotient.mk (activeWeylSetoid N k τ (halfTurnFlavor a b)))
  apply Subtype.ext
  exact half_turn_paired_inversion_square nc z.val z.property.1.2.2.1.1 z.property.1.2.2.1.2.1

theorem half_turn_actual_center_neg_involutive(Ek:Even k){Y:Flavors}:
    Function.Involutive (actualCenterOrbit (N:=N) (k:=k) (τ:=τ) (Y:=Y) (c:=-1)
      (neg_ne_zero.mpr one_ne_zero) (by rw [Ek.neg_pow,one_pow])):=by
  intro o
  refine Quotient.inductionOn o ?_
  intro z
  apply congrArg (Quotient.mk (activeWeylSetoid N k τ Y))
  apply Subtype.ext
  funext u
  simp [actualCenterActiveRoot,actualCenterPoint]

theorem half_turn_paired_inversion_orbit_bijective (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k):
    Function.Bijective (halfTurnPairedInversionOrbit (N:=N) ha hb nc nt C Ek):=by
  let X:=Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))
  let T:X→X:=halfTurnPairedInversionOrbit ha hb nc nt C Ek
  have Inj:Function.Injective T:=by
    intro p q E
    have E':T (T p)=T (T q):=congrArg T E
    unfold T at E'
    rw [half_turn_paired_inversion_orbit_square ha hb nc nt C Ek p,
      half_turn_paired_inversion_orbit_square ha hb nc nt C Ek q] at E'
    exact (half_turn_actual_center_neg_involutive Ek).injective E'
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ (half_turn_flavor_nonzero ha hb) (half_turn_flavor_balanced ha hb)
  exact ⟨Inj,Finite.surjective_of_injective Inj⟩

def halfTurnPairedInversionOrbitPerm (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k):
    Equiv.Perm (Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))):=
  Equiv.ofBijective _ (half_turn_paired_inversion_orbit_bijective ha hb nc nt C Ek)

#print axioms half_turn_paired_inversion_physicalGaugeFactor
#print axioms half_turn_paired_inversion_active
#print axioms half_turn_paired_inversion_orbit_bijective
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
