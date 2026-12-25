import AdS4CFT3.D4FluxActualFockHopfReflection
import AdS4CFT3.D4FluxRaritaHopfPolynomialSlash

/-! # Genuine linear reflection intertwines the true null Dirac and slash

Reflect both the actual Fock polarization and the independent
complex polynomial coordinates. The latter swaps the two null
variables in each real plane. Using the checked finite Spin lift
and the genuine polynomial derivative chain rule, both the true
null Dirac operator and the true dual-normal Clifford map commute
with this linear reflection. It is an exact involution, not an
assumption about equality of opposite charge multiplicities.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualNullSpinHopfReflection
open D4FluxActualFockHopfReflection (mirrorKet mirrorSign mirror_involution mirror_sign_product mirror_permutation mirror_null_coefficient)
open D4FluxRaritaHopfNullClifford (dual coefficient dual_involutive)
open D4FluxRaritaHopfPolynomialDirac (nullD nullGamma null_apply)
open D4FluxRaritaHopfPolynomialCharge (nullSlash)
open D4FluxRaritaHopfPolynomialSlash (mulCoord)
open D4FluxRaritaActualPolynomialOps (P F dp dp_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def dualEquiv:Axis≃Axis where
  toFun:=dual
  invFun:=dual
  left_inv:=dual_involutive
  right_inv:=dual_involutive

def reflectNull:F→ₗ[ℂ]F where
  toFun f c s:=C (mirrorSign c s:ℂ)*rename dual (f c (mirrorKet s))
  map_add' f g:=by funext c s;simp [map_add,mul_add]
  map_smul' a f:=by funext c s;simp [map_smul,mul_smul_comm]

theorem reflect_apply (f:F) (c:Bool) (s:Ket):
    reflectNull f c s=C (mirrorSign c s:ℂ)*rename dual (f c (mirrorKet s)):=rfl

theorem reflect_involution (f:F):reflectNull (reflectNull f)=f:=by
  funext c s
  rw [reflect_apply,reflect_apply,map_mul,rename_C,rename_rename,
    show dual ∘ dual=id from funext dual_involutive,rename_id_apply,mirror_involution,
    ←mul_assoc,←map_mul,←Int.cast_mul,mirror_sign_product,Int.cast_one,map_one,one_mul]

def nullReflectEquiv:F≃ₗ[ℂ]F:=
  LinearEquiv.ofLinear reflectNull reflectNull
    (LinearMap.ext reflect_involution) (LinearMap.ext reflect_involution)

theorem reflection_derivative (i:Axis) (f:F):
    reflectNull (dp i f)=dp (dual i) (reflectNull f):=by
  funext c s
  rw [reflect_apply,dp_apply,dp_apply,reflect_apply,pderiv_C_mul,
    pderiv_rename (f:=dual) dualEquiv.injective]

theorem reflection_gamma (i:Axis) (f:F):
    reflectNull (nullGamma i f)=nullGamma (dual i) (reflectNull f):=by
  funext c s
  rw [reflect_apply,null_apply,null_apply,reflect_apply,map_mul,rename_C,mirror_permutation]
  simp only [←mul_assoc,←map_mul,←Int.cast_mul,mirror_null_coefficient]

theorem reflection_D (f:F):reflectNull (nullD f)=nullD (reflectNull f):=by
  unfold nullD
  rw [map_sum]
  simp only [reflection_gamma,reflection_derivative]
  exact Equiv.sum_comp dualEquiv (fun i:Axis=>nullGamma i (dp i (reflectNull f)))

theorem reflection_mulCoord (i:Axis) (f:F):
    reflectNull (mulCoord i f)=mulCoord (dual i) (reflectNull f):=by
  funext c s
  simp only [reflect_apply,mulCoord,map_mul,rename_X]
  ring

theorem nullSlash_sum (f:F):
    nullSlash f=∑i:Axis,(1/2:ℂ) • mulCoord i (nullGamma (dual i) f):=by
  funext c s
  unfold nullSlash
  simp only [Finset.sum_apply,mulCoord,null_apply,Pi.smul_apply,smul_eq_C_mul,div_eq_mul_inv,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_one,mul_one]
  ring

theorem reflection_slash (f:F):reflectNull (nullSlash f)=nullSlash (reflectNull f):=by
  rw [nullSlash_sum,nullSlash_sum,map_sum]
  simp only [map_smul,reflection_mulCoord,reflection_gamma,dual_involutive]
  have E:=Equiv.sum_comp dualEquiv (fun i:Axis=>(1/2:ℂ) • mulCoord i (nullGamma (dual i) (reflectNull f)))
  simpa only [dualEquiv,Equiv.coe_fn_mk,dual_involutive] using E

end D4FluxActualNullSpinHopfReflection
#print axioms AdS4CFT3.D4FluxActualNullSpinHopfReflection.reflection_D
#print axioms AdS4CFT3.D4FluxActualNullSpinHopfReflection.reflection_slash
