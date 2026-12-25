import AdS4CFT3.D4FluxActualFockHopfReflectionFinite

/-! # Actual Weyl reflection of all four Hopf planes

Reflect the real imaginary-coordinate axis in each of the four
complex planes. This is the orientation-preserving orthogonal
transformation reversing the Hopf circle. Its Spin lift in the
actual Fock realization is the product of the four odd-axis
Clifford matrices. That product complements every occupation bit,
preserves Weyl chirality, and has only real signs, squaring to
identity. Check explicitly that it intertwines each actual null
Clifford matrix with its dual and negates the actual Fock charge.
This is an actual linear charge-reflection operation, not an
inferred symmetry of a counting character.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFockHopfReflection
open D4FluxEightCliffordChiralRealization (Ket S flip phase roots root_add G)
open D4FluxRaritaHopfNullClifford (dual coefficient)
open D4FluxChiralRaritaTwoFormRank (Axis)
set_option backward.isDefEq.respectTransparency false

theorem mirror_null_coefficient (c:Bool) (s:Ket) (i:Axis):
    mirrorSign c s*coefficient c i (mirrorKet s)=
      coefficient c (dual i) s*mirrorSign (!c) (flip (dual i) s):=by
  fin_cases i <;> cases c <;> fin_cases s <;> decide

def reflectSpin (c:Bool):S→ₗ[ℂ]S where
  toFun v s:=(mirrorSign c s:ℂ)*v (mirrorKet s)
  map_add' u v:=by funext s;simp [mul_add]
  map_smul' r u:=by funext s;simp [smul_eq_mul,mul_left_comm]

theorem actual_clifford_lift (c:Bool) (v:S):
    reflectSpin c v=G c 1 (G (!c) 3 (G c 5 (G (!c) 7 v))):=by
  funext s
  change (mirrorSign c s:ℂ)*v (mirrorKet s)=_
  rw [←sign_as_root]
  simp only [mirrorPhase,mirrorKet,root_add,G,LinearMap.coe_mk,AddHom.coe_mk,Bool.not_not]
  ring

theorem reflect_involution (c:Bool) (v:S):reflectSpin c (reflectSpin c v)=v:=by
  funext s
  change (mirrorSign c s:ℂ)*((mirrorSign c (mirrorKet s):ℂ)*v (mirrorKet (mirrorKet s)))=v s
  rw [←mul_assoc,←Int.cast_mul,mirror_sign_product,Int.cast_one,mirror_involution,one_mul]

def reflectEquiv (c:Bool):S≃ₗ[ℂ]S:=
  LinearEquiv.ofLinear (reflectSpin c) (reflectSpin c)
    (LinearMap.ext (reflect_involution c)) (LinearMap.ext (reflect_involution c))

end D4FluxActualFockHopfReflection
#print axioms AdS4CFT3.D4FluxActualFockHopfReflection.actual_clifford_lift
#print axioms AdS4CFT3.D4FluxActualFockHopfReflection.mirror_null_coefficient
