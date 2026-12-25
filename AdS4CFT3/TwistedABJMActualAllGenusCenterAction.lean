import AdS4CFT3.TwistedABJMAllGenusAntiFixedSectorPositivity
/-! # Center dilation on the current physical all-genus orbit set

The old squared genus-three handle was center invariant. The
current, unsquared gauge determinant and integer-flux Ramond
weight are separately invariant under the actual common level-k
center dilation: every pair ratio and physical half-ratio is
unchanged. This addresses phase cancellation on the full active
spectrum without assigning spurious independent phases to center
copies. The proof uses the genuine current active orbit
rather than a return to the old squared-handle spectrum. -/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Matrix Complex
variable {N k:ℕ}{τ c:ℂ}{Y H:Flavors}

def actualCenterPoint(c:ℂ)(z:CoeffPoint N):CoeffPoint N:=fun i=>c*z i

theorem actual_center_lower(c:ℂ)(z:CoeffPoint N)(i:Fin N):
    lowerTuple (actualCenterPoint c z) i=c*lowerTuple z i:=rfl

theorem actual_center_upper(c:ℂ)(z:CoeffPoint N)(j:Fin N):
    upperTuple (actualCenterPoint c z) j=c*upperTuple z j:=rfl

theorem actual_center_pair_ratio(nc:c≠0)(z:CoeffPoint N)(i j:Fin N):
    upperTuple (actualCenterPoint c z) j/lowerTuple (actualCenterPoint c z) i=
      upperTuple z j/lowerTuple z i:=mul_div_mul_left _ _ nc

theorem actual_center_regular(nc:c≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    configurationRegular Y (lowerTuple (actualCenterPoint c z)) (upperTuple (actualCenterPoint c z)):=by
  refine ⟨fun i=>mul_ne_zero nc (R.1 i),fun j=>mul_ne_zero nc (R.2.1 j),?_⟩
  intro i j
  rw [actual_center_pair_ratio nc]
  exact R.2.2 i j

theorem actual_center_solution(nc:c≠0)(C:c^k=1)(z:CoeffPoint N)
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    solutions k τ Y (lowerTuple (actualCenterPoint c z)) (upperTuple (actualCenterPoint c z)):=by
  constructor
  · intro i
    unfold lowRow
    simp_rw [actual_center_pair_ratio nc,actual_center_lower,mul_pow,C,one_mul]
    exact S.1 i
  · intro j
    unfold highRow
    simp_rw [actual_center_pair_ratio nc,actual_center_upper,mul_pow,C,one_mul]
    exact S.2 j

theorem actual_center_regular_vacuum(nc:c≠0)(C:c^k=1){z:CoeffPoint N}
    (V:OriginalRegularVacuum k τ Y z):OriginalRegularVacuum k τ Y (actualCenterPoint c z):=by
  refine ⟨?_,?_,actual_center_regular nc z V.2.2.1,actual_center_solution nc C z V.2.2.2⟩
  · intro i j E;exact V.1 (mul_left_cancel₀ nc E)
  · intro i j E;exact V.2.1 (mul_left_cancel₀ nc E)

theorem actual_center_logJacobian(nc:c≠0)(q:ℂ)(Y:Flavors)(z:CoeffPoint N):
    originalLogJacobian q Y (lowerTuple (actualCenterPoint c z)) (upperTuple (actualCenterPoint c z))=
      originalLogJacobian q Y (lowerTuple z) (upperTuple z):=by
  unfold originalLogJacobian
  simp_rw [actual_center_pair_ratio nc]

theorem actual_center_originalJacobian(nc:c≠0)(C:c^k=1)(z:CoeffPoint N)
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    originalJacobian k τ Y (lowerTuple (actualCenterPoint c z)) (upperTuple (actualCenterPoint c z))=
      originalJacobian k τ Y (lowerTuple z) (upperTuple z):=by
  rw [original_on_solutions (actual_center_solution nc C z S),original_on_solutions S,
    actual_center_logJacobian nc]

theorem actual_vectorWeyl_center_scale(nc:c≠0)(x:Fin N→ℂ):
    vectorWeyl (fun i=>c*x i)=vectorWeyl x:=by
  unfold vectorWeyl
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  unfold vectorEntry
  split_ifs <;>simp [mul_div_mul_left _ _ nc]

theorem actual_center_physicalGaugeFactor(nc:c≠0)(C:c^k=1)(z:CoeffPoint N)
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    physicalGaugeFactor k τ Y (actualCenterPoint c z)=physicalGaugeFactor k τ Y z:=by
  unfold physicalGaugeFactor
  rw [actual_center_originalJacobian nc C z S]
  change _/(vectorWeyl (fun i=>c*lowerTuple z i)*vectorWeyl (fun j=>c*upperTuple z j))=_
  rw [actual_vectorWeyl_center_scale nc,actual_vectorWeyl_center_scale nc]

theorem actual_center_active(nc:c≠0)(C:c^k=1){z:CoeffPoint N}
    (V:ActiveOriginalVacuum k τ Y z):ActiveOriginalVacuum k τ Y (actualCenterPoint c z):=by
  have A:=actual_center_regular_vacuum nc C V.1
  have R:=A.2.2.1
  have D:(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det≠0:=by
    intro E;apply V.2;simp [handleElement,E]
  have DX:(originalJacobian k τ Y (lowerTuple (actualCenterPoint c z)) (upperTuple (actualCenterPoint c z))).det≠0:=by
    rw [actual_center_originalJacobian nc C z V.1.2.2.2];exact D
  have W1:=Star.OddChain.vector_weyl_nonzero_of_distinct _ A.1 R.1
  have W2:=Star.OddChain.vector_weyl_nonzero_of_distinct _ A.2.1 R.2.1
  have C0:cartanWeight (lowerTuple (actualCenterPoint c z)) (upperTuple (actualCenterPoint c z))≠0:=by
    unfold cartanWeight
    exact prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (mul_ne_zero (R.1 i) (R.2.1 i)))
  refine ⟨A,?_⟩
  unfold handleElement fullDenominator
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero 2 DX))
      (actual_chiralNumerator_nonzero R))
    (pow_ne_zero 2 (mul_ne_zero C0 (mul_ne_zero W1 W2)))

def actualCenterActiveRoot(nc:c≠0)(C:c^k=1)(z:ActiveOriginalPoint N k τ Y):
    ActiveOriginalPoint N k τ Y:=⟨actualCenterPoint c z.val,actual_center_active nc C z.property⟩

theorem actual_center_weyl(c:ℂ){z w:CoeffPoint N}(W:WeylEquivalent z w):
    WeylEquivalent (actualCenterPoint c z) (actualCenterPoint c w):=by
  obtain ⟨ex,ey,X,Z⟩:=W
  refine ⟨ex,ey,?_,?_⟩
  · funext i
    rw [actual_center_lower,Function.comp_apply,actual_center_lower,X,Function.comp_apply]
  · funext j
    rw [actual_center_upper,Function.comp_apply,actual_center_upper,Z,Function.comp_apply]

def actualCenterOrbit(nc:c≠0)(C:c^k=1):
    Quotient (activeWeylSetoid N k τ Y)→Quotient (activeWeylSetoid N k τ Y):=
  Quotient.map (actualCenterActiveRoot nc C) (fun z w E=>
    (activeWeylSetoid_is_original_permutation _ _).mpr
      (actual_center_weyl c ((activeWeylSetoid_is_original_permutation z w).mp E)))

theorem actual_center_orbit_mul {d:ℂ}(nc:c≠0)(C:c^k=1)(nd:d≠0)(D:d^k=1)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    actualCenterOrbit nc C (actualCenterOrbit nd D o)=
      actualCenterOrbit (mul_ne_zero nc nd) (by rw [mul_pow,C,D,mul_one]) o:=by
  refine Quotient.inductionOn o ?_
  intro z
  apply congrArg (Quotient.mk (activeWeylSetoid N k τ Y))
  apply Subtype.ext
  funext i
  simp [actualCenterActiveRoot,actualCenterPoint,mul_assoc]

theorem actual_center_one_orbit(o:Quotient (activeWeylSetoid N k τ Y)):
    actualCenterOrbit (c:=1) one_ne_zero (one_pow k) o=o:=by
  refine Quotient.inductionOn o ?_
  intro z
  apply congrArg (Quotient.mk (activeWeylSetoid N k τ Y))
  apply Subtype.ext
  funext i
  simp [actualCenterActiveRoot,actualCenterPoint]
 
#print axioms actual_center_active
#print axioms actual_center_physicalGaugeFactor
#print axioms actual_center_orbit_mul
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
