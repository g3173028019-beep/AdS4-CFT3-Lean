import AdS4CFT3.TwistedABJMRankOneExplicitNormalizedJacobian
import AdS4CFT3.TwistedABJMStrictAllGenusBoundaryIdeal
/-! # Explicit abelian unit-ideal certificates for the two physical boundaries

At rank one the Weyl discriminant generator is literally
one, providing a trivial exact nonzero-handle boundary
witness for any level. For the strict all-genus system,
the normalized abelian Jacobian identity, multiplied
by the square of the saturation reciprocal times xyA,
gives an explicit finite combination of the four
physical generators which equals one.

The proof works for all k>0 and all nonzero balanced
fugacities. It constructs polynomial witnesses in the
original symmetric coefficient variables and the
saturation variable; it is not merely an existence
argument through Nullstellensatz or a numerical check. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

def rankOneBoundaryRename:RankOneQuotientPolynomial→ₐ[ℂ] WeylBoundaryPolynomial 1:=
  MvPolynomial.rename some

def rankOneStrictLiftCertificate(k:ℕ)(τ:ℂ)(Y:Flavors):
    WeylBoundaryEquation 1→WeylBoundaryPolynomial 1:=
  let ρ:=rankOneBoundaryRename
  let x:=ρ rankOneRootX
  let y:=ρ rankOneRootY
  let A:=ρ (rankOneMatterA Y)
  let D:=ρ (rankOneMatterD Y)
  let h:=(MvPolynomial.X none*x*y*A)^2*MvPolynomial.C ((k:ℂ)^2)⁻¹
  let f:WeylBoundaryPolynomial 1:=MvPolynomial.C (Y 2*Y 3)⁻¹
  let s:=MvPolynomial.X none*x*y*A*D-1
  fun i=>match i with
    | none=>-(s+2)
    | some none=>h*x*y*f
    | some (some (.inl _))=>-(h*ρ (rankOneLowerJacobianRemainder k τ Y))
    | some (some (.inr _))=>-(h*ρ (rankOneUpperJacobianRemainder k Y)*f)

theorem rank_one_weyl_constant_generator(k:ℕ)(τ:ℂ)(Y:Flavors):
    nonzeroWeightWeylBoundaryEquations 1 k τ Y (some none)=1:=by
  simp [nonzeroWeightWeylBoundaryEquations,rank_one_weyl_polynomial_constant_one]

theorem rank_one_explicit_nonzero_weight_identity(k:ℕ)(τ:ℂ)(Y:Flavors):
    ∑i:WeylBoundaryEquation 1,
      (Pi.single (M:=fun _ : WeylBoundaryEquation 1=>WeylBoundaryPolynomial 1) (some none) 1) i*
      nonzeroWeightWeylBoundaryEquations 1 k τ Y i=1:=by
  rw [sum_eq_single (some none)]
  · simp [rank_one_weyl_constant_generator]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

set_option maxHeartbeats 800000 in
theorem rank_one_explicit_strict_identity(k:ℕ)(hk:0<k)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    ∑i:WeylBoundaryEquation 1,rankOneStrictLiftCertificate k τ Y i*
      strictPhysicalBoundaryEquations 1 k τ Y i=1:=by
  let ρ:=rankOneBoundaryRename
  let x:=ρ rankOneRootX
  let y:=ρ rankOneRootY
  let A:=ρ (rankOneMatterA Y)
  let D:=ρ (rankOneMatterD Y)
  let L:=ρ (rankOneNormalizedLower k Y)
  let U:=ρ (rankOneNormalizedUpper k τ Y)
  let J:=ρ (rankOneNormalizedJacobian k τ Y)
  let mL:=ρ (rankOneLowerJacobianRemainder k τ Y)
  let mU:=ρ (rankOneUpperJacobianRemainder k Y)
  let b:=MvPolynomial.X (σ:=WeylBoundaryVariable 1) (R:=ℂ) none
  let h:=(b*x*y*A)^2*MvPolynomial.C ((k:ℂ)^2)⁻¹
  let f:WeylBoundaryPolynomial 1:=MvPolynomial.C (Y 2*Y 3)⁻¹
  let c:=MvPolynomial.C (σ:=WeylBoundaryVariable 1) (Y 2*Y 3)
  let K:=((k:WeylBoundaryPolynomial 1)^2)
  let s:=b*x*y*A*D-1
  have C:f*c=1:=by
    unfold f c
    rw [←map_mul,inv_mul_cancel₀ (mul_ne_zero (ny 2) (ny 3)),map_one]
  have Hk:MvPolynomial.C ((k:ℂ)^2)⁻¹*K=1:=by
    unfold K
    rw [←show (MvPolynomial.C (k:ℂ):WeylBoundaryPolynomial 1)=(k:WeylBoundaryPolynomial 1) from map_natCast _ _,
      ←map_pow,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hk.ne')),map_one]
  have E:x*y*J=K*D^2+L*mL+U*mU:=by
    have E:=congrArg ρ (rank_one_normalized_jacobian_ideal_identity k τ Y)
    simp only [map_mul,map_pow,map_add,map_natCast] at E
    exact E
  have Fc:ρ (MvPolynomial.C (Y 2*Y 3))=c:=by
    change MvPolynomial.rename some (MvPolynomial.C (Y 2*Y 3))=MvPolynomial.C (Y 2*Y 3)
    rw [MvPolynomial.rename_C]
  have FL:strictPhysicalBoundaryEquations 1 k τ Y (some (some (.inl 0)))=L:=by
    change ρ (quotientRowPolynomial k τ Y (.inl 0))=L
    rw [rank_one_lower_quotient_polynomial]
  have FU:strictPhysicalBoundaryEquations 1 k τ Y (some (some (.inr 0)))=c*U:=by
    change ρ (quotientRowPolynomial k τ Y (.inr 0))=c*U
    rw [rank_one_upper_quotient_polynomial k τ ny B,map_mul,Fc]
  have FD:strictPhysicalBoundaryEquations 1 k τ Y (some none)=c*J:=by
    change ρ (quotientWeylFactorsPolynomial 1*quotientDeterminantPolynomial 1 k τ Y)=c*J
    rw [rank_one_weyl_polynomial_constant_one,one_mul,rank_one_quotient_determinant_polynomial k τ ny B,map_mul,Fc]
  have FS:strictPhysicalBoundaryEquations 1 k τ Y none=s:=by
    change b*ρ (quotientMatterFactorsPolynomial 1 Y)-1=s
    rw [rank_one_matter_polynomial_explicit,map_mul,map_mul,map_mul]
    change b*(x*y*A*D)-1=b*x*y*A*D-1
    ring
  have H:∑i:WeylBoundaryEquation 1,rankOneStrictLiftCertificate k τ Y i*
      strictPhysicalBoundaryEquations 1 k τ Y i=
        -(s+2)*s+(h*x*y*f)*(c*J)+(-(h*mL))*L+(-(h*mU*f))*(c*U):=by
    rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_sum_type,Fin.sum_univ_one,Fin.sum_univ_one]
    rw [FL,FU,FD,FS]
    change _=_
    unfold rankOneStrictLiftCertificate
    change -(s+2)*s+((h*x*y*f)*(c*J)+((-(h*mL))*L+(-(h*mU*f))*(c*U)))=_
    ring
  rw [H]
  calc
    _=-(s+2)*s+h*x*y*(f*c)*J-h*mL*L-h*mU*(f*c)*U:=by ring
    _=h*(x*y*J-L*mL-U*mU)-(s+2)*s:=by rw [C];ring
    _=h*(K*D^2)-(s+2)*s:=by rw [E];ring
    _=(b*x*y*A)^2*(MvPolynomial.C ((k:ℂ)^2)⁻¹*K)*D^2-(s+2)*s:=by unfold h;ring
    _=1:=by rw [Hk];unfold s;ring

theorem rank_one_strict_boundary_from_constructive_identity(k:ℕ)(hk:0<k)(τ:ℂ){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y):strictPhysicalBoundaryExcludedAtRank 1 k τ Y:=
  (strict_physical_boundary_iff_exact_identity 1 k τ Y ny).mpr
    ⟨rankOneStrictLiftCertificate k τ Y,rank_one_explicit_strict_identity k hk τ ny B⟩

#print axioms rank_one_explicit_nonzero_weight_identity
#print axioms rank_one_explicit_strict_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
