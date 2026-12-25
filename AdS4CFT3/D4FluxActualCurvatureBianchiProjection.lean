import AdS4CFT3.D4FluxActualRawCurvaturePairIso
import AdS4CFT3.D4FluxActualAlternatingFourExtension

/-! # The actual algebraic Bianchi projection

The cyclic sum divided by three of a pair-antisymmetric
pair-symmetric curvature tensor is an actual fully alternating
four-tensor. On a genuine alternating tensor the projection
is the identity. Thus the Bianchi constraints are precisely
the kernel of a split surjection onto the true 70-dimensional
four-coefficient exterior space. This establishes independence
of those constraints in actual ambient curvature coordinates. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCurvatureBianchiProjection
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualTensorWeylConstruction
open D4FluxActualRawCurvaturePairIso
open D4FluxActualAlternatingFourCoordinates (alternating)
open D4FluxActualAlternatingFourExtension (altSpace alt_rank)

def cyclic (W:Curv):Curv:=fun i a j b=>(W i a j b+W i j b a+W i b a j)/3
theorem cyclic_alt (W:raw):alternating (cyclic W.1):=by
  refine ⟨?_,?_,?_⟩ <;>intro i a j b <;>unfold cyclic
  · rw [W.2.1 a i j b,W.2.2.2 a j b i,W.2.1 b i a j,
      W.2.2.2 a b i j,W.2.2.1 i j a b]
    ring
  · rw [W.2.2.1 i a b j,W.2.2.1 i j a b,W.2.2.1 i b j a]
    ring
  · rw [W.2.2.1 i a b j,W.2.2.1 i b j a,W.2.2.1 i j a b]
    ring

theorem alt_raw (W:altSpace):W.1∈raw:=by
  refine ⟨W.2.1,W.2.2.2,?_⟩
  intro i a j b
  rw [W.2.2.1 i a j b,W.2.1 i j a b,W.2.2.2 j i a b,W.2.2.1 j i b a]
  ring
theorem alt_cyclic (W:altSpace):cyclic W.1=W.1:=by
  funext i a j b
  unfold cyclic
  rw [W.2.2.2 i j b a,W.2.2.1 i j a b,W.2.2.1 i b a j,W.2.2.2 i a b j]
  ring

def bianchiMap:raw→ₗ[ℂ] altSpace where
  toFun W:=⟨cyclic W.1,cyclic_alt W⟩
  map_add' W V:=by
    apply Subtype.ext
    funext i a j b
    simp only [cyclic,Submodule.coe_add,Pi.add_apply]
    ring
  map_smul' r W:=by
    apply Subtype.ext
    funext i a j b
    simp only [cyclic,SetLike.val_smul,Pi.smul_apply,smul_eq_mul]
    ring
def sectionMap:altSpace→ₗ[ℂ]raw where
  toFun W:=⟨W.1,alt_raw W⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem section_right (W:altSpace):bianchiMap (sectionMap W)=W:=Subtype.ext (alt_cyclic W)
theorem bianchi_surjective:Function.Surjective bianchiMap:=fun W=>⟨sectionMap W,section_right W⟩
def algebraicSpace:=LinearMap.ker bianchiMap
theorem algebraic_mem (W:raw):W∈algebraicSpace↔bianchi W.1:=by
  rw [algebraicSpace,LinearMap.mem_ker]
  constructor
  · intro h i a j b
    have E:=congrArg (fun V:altSpace=>V.1 i a j b) h
    change cyclic W.1 i a j b=0 at E
    unfold cyclic at E
    linear_combination 3*E
  · intro h
    apply Subtype.ext
    funext i a j b
    change cyclic W.1 i a j b=0
    unfold cyclic
    rw [h i a j b,zero_div]
theorem bianchi_rank_nullity:
    Module.finrank ℂ algebraicSpace+70=Module.finrank ℂ raw:=by
  have E:=LinearMap.finrank_range_add_finrank_ker bianchiMap
  rw [LinearMap.range_eq_top.mpr bianchi_surjective,finrank_top,alt_rank] at E
  linarith
end D4FluxActualCurvatureBianchiProjection
#print axioms AdS4CFT3.D4FluxActualCurvatureBianchiProjection.bianchi_surjective
#print axioms AdS4CFT3.D4FluxActualCurvatureBianchiProjection.bianchi_rank_nullity
