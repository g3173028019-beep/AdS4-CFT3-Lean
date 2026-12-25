import AdS4CFT3.D4FluxActualFourVariableTangencyRankCore

/-! # Explicit antisymmetric potential for the true four-variable tangent kernel

For a homogeneous polynomial vector f of positive degree N with
Σ z_i f_i=0, differentiation gives
  Σ z_i ∂_j f_i = −f_j,
whereas Euler gives Σ z_i ∂_i f_j=N f_j. Thus a genuine
antisymmetric potential A_ij=(∂_i f_j−∂_j f_i)/(N+1) reconstructs
the whole tangent vector as f_j=Σ z_i A_ij. Conversely every
antisymmetric potential has tangent divergence zero. This is
the explicit linear generator map for the highest-charge
transverse four-slot angular coefficient kernel, before its
separate actual physical Cartesian coframe transport.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFourVariableTangencyKoszul
open D4FluxActualFourVariableTangencyRankCore (Axis4 P4 space space_mem multiplyCoordinate partialCoordinate tangent)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

abbrev PotentialArray (n:ℕ):=Axis4→Axis4→space n

def skewPotential (n:ℕ):Submodule ℂ (PotentialArray n) where
  carrier:={A|∀i j,A i j= -A j i}
  zero_mem':=by intro i j;simp
  add_mem':=by intro A B hA hB i j; simp only [Pi.add_apply,hA i j,hB i j,neg_add]
  smul_mem':=by intro a A hA i j; simp only [Pi.smul_apply,hA i j,smul_neg]

def potentialDivergence (n:ℕ):skewPotential n→ₗ[ℂ](Axis4→space (n+1)) where
  toFun A j:=∑i:Axis4,multiplyCoordinate n i (A.val i j)
  map_add' A B:=by funext j;simp [Finset.sum_add_distrib]
  map_smul' a A:=by funext j;simp [Finset.smul_sum]

theorem tangent_value (n:ℕ) (f:Axis4→space n):
    (tangent n f).val=∑j:Axis4,X j*(f j).val:=by
  change (∑j:Axis4,multiplyCoordinate n j (f j)).val=_
  rw [Submodule.coe_sum]
  rfl

theorem divergence_value (n:ℕ) (A:skewPotential n) (j:Axis4):
    (potentialDivergence n A j).val=∑i:Axis4,X i*(A.val i j).val:=by
  change (∑i:Axis4,multiplyCoordinate n i (A.val i j)).val=_
  rw [Submodule.coe_sum]
  rfl

theorem divergence_tangent_zero (n:ℕ) (A:skewPotential n):
    tangent (n+1) (potentialDivergence n A)=0:=by
  apply Subtype.ext
  rw [tangent_value]
  change (∑j:Axis4,X j*(potentialDivergence n A j).val)=0
  simp only [divergence_value,Finset.mul_sum]
  let T:P4:=∑j:Axis4,∑i:Axis4,X j*(X i*(A.val i j).val)
  change T=0
  have H:T=-T:=by
    unfold T
    conv_lhs=>rw [Finset.sum_comm]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (A.val j i).val= -(A.val i j).val from congrArg Subtype.val (A.2 j i)]
    ring
  have E:(2:ℂ) • T=0:=by
    rw [two_smul]
    conv_lhs=>rhs;rw [H]
    exact add_neg_cancel T
  exact (smul_eq_zero.mp E).resolve_left (by norm_num)

def tangentKernel (n:ℕ):Submodule ℂ (Axis4→space n):=LinearMap.ker (tangent n)

def skewDerivative (n:ℕ) (f:tangentKernel (n+1)) :PotentialArray n:=
  fun i j=>partialCoordinate n i (f.val j)-partialCoordinate n j (f.val i)

theorem derivative_skew (n:ℕ) (f:tangentKernel (n+1)):
    skewDerivative n f∈skewPotential n:=by
  intro i j
  change partialCoordinate n i (f.val j)-partialCoordinate n j (f.val i)=
    -(partialCoordinate n j (f.val i)-partialCoordinate n i (f.val j))
  rw [neg_sub]

def exactPotential (n:ℕ):tangentKernel (n+1)→ₗ[ℂ]skewPotential n where
  toFun f:=((n:ℂ)+2)⁻¹ • ⟨skewDerivative n f,derivative_skew n f⟩
  map_add' f g:=by
    apply Subtype.ext
    funext i j
    simp only [Submodule.coe_smul,Submodule.coe_add,Pi.smul_apply,Pi.add_apply,skewDerivative,map_add,smul_sub,smul_add]
    abel
  map_smul' r f:=by
    apply Subtype.ext
    funext i j
    simp only [Submodule.coe_smul,Pi.smul_apply,skewDerivative,map_smul,smul_sub,smul_smul,RingHom.id_apply]
    rw [mul_comm r]

theorem differentiated_constraint (n:ℕ) (f:tangentKernel (n+1)) (j:Axis4):
    (∑i:Axis4,X i*pderiv j (f.val i).val)= -(f.val j).val:=by
  have H:=congrArg Subtype.val f.2
  rw [tangent_value] at H
  change (∑i:Axis4,X i*(f.val i).val)=0 at H
  have E:=congrArg (fun p:P4=>pderiv j p) H
  simp only [map_sum,pderiv_mul,pderiv_X,map_zero,Finset.sum_add_distrib] at E
  have F:(∑i:Axis4,(Pi.single (M:=fun _:Axis4=>P4) j 1 i)*(f.val i).val)=(f.val j).val:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ N
      simp [Pi.single_apply,Ne.symm N]
    · simp
  rw [F] at E
  exact eq_neg_of_add_eq_zero_right E

theorem euler_component (n:ℕ) (f:tangentKernel (n+1)) (j:Axis4):
    (∑i:Axis4,X i*pderiv i (f.val j).val)=((n:ℂ)+1) • (f.val j).val:=by
  have E:=((space_mem _ _).mp (f.val j).2).sum_X_mul_pderiv
  rw [←Nat.cast_smul_eq_nsmul ℂ,Nat.cast_add,Nat.cast_one] at E
  exact E

theorem exact_reconstruction (n:ℕ) (f:tangentKernel (n+1)):
    potentialDivergence n (exactPotential n f)=f.val:=by
  funext j
  apply Subtype.ext
  rw [divergence_value]
  change (∑i:Axis4,X i*(((n:ℂ)+2)⁻¹ •
    (pderiv i (f.val j).val-pderiv j (f.val i).val)))=_
  simp only [mul_smul_comm,←Finset.smul_sum,mul_sub,Finset.sum_sub_distrib]
  rw [euler_component,differentiated_constraint,sub_neg_eq_add]
  have E:((n:ℂ)+1) • (f.val j).val+(f.val j).val=((n:ℂ)+2) • (f.val j).val:=by
    module
  rw [E,smul_smul,inv_mul_cancel₀ (by exact_mod_cast (by omega:n+2≠0)),one_smul]

def physicalKernelGenerator (n:ℕ):skewPotential n→ₗ[ℂ]tangentKernel (n+1) where
  toFun A:=⟨potentialDivergence n A,divergence_tangent_zero n A⟩
  map_add' A B:=Subtype.ext (map_add (potentialDivergence n) _ _)
  map_smul' r A:=Subtype.ext (map_smul (potentialDivergence n) _ _)

theorem exact_generator_right_inverse (n:ℕ) (f:tangentKernel (n+1)):
    physicalKernelGenerator n (exactPotential n f)=f:=
  Subtype.ext (exact_reconstruction n f)

theorem complete_skew_generation (n:ℕ):Function.Surjective (physicalKernelGenerator n):=
  fun f=>⟨exactPotential n f,exact_generator_right_inverse n f⟩

end D4FluxActualFourVariableTangencyKoszul
#print axioms AdS4CFT3.D4FluxActualFourVariableTangencyKoszul.exact_generator_right_inverse
