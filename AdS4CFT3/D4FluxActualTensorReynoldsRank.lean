import AdS4CFT3.D4FluxActualTensorExactReynolds
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Equivariant finite exact-rank sequence after Reynolds restriction

The true kernel of the restricted map is the fixed-character
subspace of the true ordinary kernel, with inverse the identity
on underlying vectors. Consequently a surjective equivariant
map of finite modules gives the exact dimension identity in
every twisted cyclic sector. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorReynoldsRank
open D4FluxActualTensorExactReynolds
open D4FluxActualFormCircleCharacter (angle)
variable {E F:Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

def kerCircle (A:Circle E) (B:Circle F) (L:E→ₗ[ℂ]F)
    (h:∀t v,L (A.turn t v)=B.turn t (L v)):Circle (LinearMap.ker L) where
  turn t:=
    { toFun:=fun x=>⟨A.turn t x.1,LinearMap.mem_ker.mpr (by rw [h,LinearMap.mem_ker.mp x.2,map_zero])⟩
      map_add':=fun x y=>Subtype.ext (map_add (A.turn t) x.1 y.1)
      map_smul':=fun r x=>Subtype.ext (map_smul (A.turn t) r x.1) }
  zero x:=Subtype.ext (A.zero x.1)
  add t s x:=Subtype.ext (A.add t s x.1)
  period t x:=Subtype.ext (A.period t x.1)
theorem ker_twist_val (A:Circle E) (B:Circle F) (L:E→ₗ[ℂ]F)
    (h:∀t v,L (A.turn t v)=B.turn t (L v)) (t:ℝ) (m:ℤ) (x:LinearMap.ker L):
    (twist (kerCircle A B L h) m t x).1=twist A m t x.1:=rfl

def kerFixedEquiv (A:Circle E) (B:Circle F) (L:E→ₗ[ℂ]F)
    (h:∀t v,L (A.turn t v)=B.turn t (L v)) (k:ℕ) (m:ℤ):
    LinearMap.ker (restrictFixed A B L h k m)≃ₗ[ℂ]fixed (kerCircle A B L h) k m where
  toFun x:=⟨⟨x.1.1,LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp x.2))⟩,by
    apply (fixed_mem _ _ _ _).mpr
    exact Subtype.ext ((fixed_mem _ _ _ _).mp x.1.2)⟩
  invFun x:=⟨⟨x.1.1,(fixed_mem _ _ _ _).mpr
    (congrArg Subtype.val ((fixed_mem _ _ _ _).mp x.2))⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp x.1.2))⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem quotient_rank_add [Module.Finite ℂ E]
    (A:Circle E) (B:Circle F) (L:E→ₗ[ℂ]F)
    (h:∀t v,L (A.turn t v)=B.turn t (L v)) (hs:Function.Surjective L)
    {k:ℕ} (hk:0<k) (m:ℤ):
    Module.finrank ℂ (fixed B k m)+Module.finrank ℂ (fixed (kerCircle A B L h) k m)=
      Module.finrank ℂ (fixed A k m):=by
  have E:=LinearMap.finrank_range_add_finrank_ker (restrictFixed A B L h k m)
  rw [LinearMap.range_eq_top.mpr (fixed_surjective A B L h hs hk m),finrank_top,
    (kerFixedEquiv A B L h k m).finrank_eq] at E
  exact E
end D4FluxActualTensorReynoldsRank
#print axioms AdS4CFT3.D4FluxActualTensorReynoldsRank.quotient_rank_add
