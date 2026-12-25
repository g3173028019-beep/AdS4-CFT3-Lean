import AdS4CFT3.D4FluxActualClosedMiddleFormSplit
import AdS4CFT3.D4FluxAmbientPolynomialOrientationReflection

/-! # All-level equality of the true positive and negative helicity ranks

Simultaneous reflection of the first Cartesian coordinate and
covector preserves the homogeneous closed-coclosed middle
kernel, but reverses its genuine Hodge eigenvalue. Thus the
entire two actual helicity spaces (not just their standard SO(8)
Weyl label polynomials) are linearly equivalent at each level.
Upon proving finite dimensionality of the ambient homogeneous
space, their common rank is exactly one half of the whole
closed-coclosed middle kernel. This reflection comparison alone
does not preserve a chosen Hopf charge filtration. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientHelicityReflectionRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxAmbientTangentialHarmonicFormLift (closed_mem)
open D4FluxActualClosedMiddleFormSplit (middle signed eps signed_mem split)
open D4FluxAmbientPolynomialOrientationReflection (reflect reflect_involution reflect_d reflect_codiff
  reflect_star reflect_euler reflect_degree)

theorem reflect_middle {n:ℕ} {T:Form} (h:T∈middle n):reflect T∈middle n:=by
  have H:=(closed_mem actual (n:ℂ) 4 T).mp h
  apply (closed_mem actual _ _ _).mpr
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [←reflect_euler,H.1.1.1,map_smul]
  · rw [←reflect_degree,H.1.1.2,map_smul]
  · rw [←reflect_d,H.1.2,map_zero]
  · rw [←reflect_codiff,H.2,map_zero]
theorem opposite_eps (h:Bool):eps (!h)= -eps h:=by cases h <;>norm_num [eps]
theorem reflect_signed {n:ℕ} {heavy:Bool} {T:Form} (h:T∈signed n heavy):
    reflect T∈signed n (!heavy):=by
  have H:=(signed_mem _ _ _).mp h
  apply (signed_mem _ _ _).mpr
  refine ⟨reflect_middle H.1,?_⟩
  have E:=reflect_star T
  rw [H.2,map_smul] at E
  rw [opposite_eps]
  calc
    _= -(eps heavy • reflect T):=by rw [E,neg_neg]
    _=_:=by module
def reflectHelicity (n:ℕ) (heavy:Bool):signed n heavy≃ₗ[ℂ] signed n (!heavy) where
  toFun T:=⟨reflect T.1,reflect_signed T.2⟩
  invFun T:=⟨reflect T.1,by simpa using reflect_signed T.2⟩
  left_inv T:=Subtype.ext (reflect_involution _)
  right_inv T:=Subtype.ext (reflect_involution _)
  map_add' x y:=Subtype.ext (map_add _ _ _)
  map_smul' r x:=Subtype.ext (map_smul _ _ _)
theorem equal_rank (n:ℕ):Module.finrank ℂ (signed n false)=Module.finrank ℂ (signed n true):=
  (reflectHelicity n false).finrank_eq
theorem half_total (n:ℕ) [Module.Finite ℂ (signed n false)] [Module.Finite ℂ (signed n true)]:
    Module.finrank ℂ (middle n)=2*Module.finrank ℂ (signed n false):=by
  letI:Module.Free ℂ (signed n false):=Module.Free.of_divisionRing ℂ (↥(signed n false))
  letI:Module.Free ℂ (signed n true):=Module.Free.of_divisionRing ℂ (↥(signed n true))
  rw [(split n).finrank_eq,Module.finrank_prod,←equal_rank]
  ring
end D4FluxAmbientHelicityReflectionRank
#print axioms AdS4CFT3.D4FluxAmbientHelicityReflectionRank.reflectHelicity
#print axioms AdS4CFT3.D4FluxAmbientHelicityReflectionRank.half_total
