import AdS4CFT3.D4FluxActualCubicSpinorSpace

/-! # Actual cubic Dirac kernel rank via harmonic remainder and last monogenic piece

The genuine three-term Fischer split separates the cubic
kernel into a harmonic spinor remainder and radius² times
the last monogenic piece. The two-term harmonic Fischer
equivalence was independently checked in the scalar-derived
ordinary rank proof. Computing ranks through this
intermediate harmonic space avoids a large nested product
elaboration while retaining the exact same true three
monogenic summands.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCubicSpinorRank
open D4FluxActualCubicChiralSupport (rest_support C_support support_add support_radius)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem rank_recursion)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem)
open D4FluxActualDiracLaplacianFischer (dirac_square)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D radius2)
open D4FluxRaritaPolynomialGrades (hom_add hom_radius)
open D4FluxRaritaCubicFischerSplit (Cpart rest rest_hom rest_harmonic radius_D2)
open D4FluxRaritaTangencyPreimages (a)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

theorem rest_in_HS (b:Bool) (p:ℕ) (f:Cube b p):restMap p f.1∈HS b (p+1):=by
  have H:=(cube_mem b p _).mp f.2
  rw [restMap_apply]
  apply (HS_mem b _ _).mpr
  refine ⟨⟨?_,?_⟩,rest_support (p:ℂ) H.2.2⟩
  · rw [Nat.cast_succ]
    exact rest_hom actual (p:ℂ) f.1 H.1 H.2.1
  · rw [←dirac_square]
    exact rest_harmonic actual (p:ℂ) f.1 H.1 H.2.1 (scalar_a_ne p)

def restProject (b:Bool) (p:ℕ):Cube b p→ₗ[ℂ]HS b (p+1):=
  ((restMap p).comp (Cube b p).subtype).codRestrict (HS b (p+1)) (rest_in_HS b p)
def lastProject (b:Bool) (p:ℕ) (hp:0<p):Cube b p→ₗ[ℂ]MS b (p-1):=
  ((CMap p).comp (Cube b p).subtype).codRestrict (MS b (p-1)) (C_in_MS b p hp)
def splitMap (b:Bool) (p:ℕ) (hp:0<p):Cube b p→ₗ[ℂ](HS b (p+1)×MS b (p-1)):=
  (restProject b p).prod (lastProject b p hp)

theorem split_inj (b:Bool) (p:ℕ) (hp:0<p):Function.Injective (splitMap b p hp):=by
  intro f g E
  have A:restMap p f.1=restMap p g.1:=congrArg (fun x : HS b (p+1) × MS b (p-1) =>x.1.1) E
  have C:CMap p f.1=CMap p g.1:=congrArg (fun x : HS b (p+1) × MS b (p-1) =>x.2.1) E
  rw [restMap_apply,restMap_apply] at A
  rw [CMap_apply,CMap_apply] at C
  unfold rest at A
  rw [C] at A
  apply Subtype.ext
  have E := congrArg (fun z : F => z + radius2 actual (Cpart actual (p:ℂ) g.1)) A
  simpa only [sub_add_cancel] using E

theorem split_surj (b:Bool) (p:ℕ) (hp:0<p):Function.Surjective (splitMap b p hp):=by
  rintro ⟨u,w⟩
  have U:=(HS_mem b _ _).mp u.2
  have W:=(MS_mem b _ _).mp w.2
  rw [Nat.cast_succ] at U
  rw [Nat.cast_sub (by omega:1≤p),Nat.cast_one] at W
  have H:=hom_radius W.1.1
  rw [show (p:ℂ)-1+2=(p:ℂ)+1 by ring] at H
  have Z:D actual (D actual u.1)=0:=by rw [dirac_square,U.1.2]
  have Z₁:D actual (D actual (D actual u.1))=0:=by rw [Z,map_zero]
  have Z₂:D actual (D actual (D actual (radius2 actual w.1)))=0:=by
    rw [radius_D2 actual _ _ W.1,map_smul,W.1.2,smul_zero]
  let f:Cube b p:=⟨u.1+radius2 actual w.1,(cube_mem b p _).mpr
    ⟨hom_add U.1.1 H,by simp only [map_add,Z₁,Z₂,zero_add],support_add U.2 (support_radius W.2)⟩⟩
  have C:Cpart actual (p:ℂ) f.1=w.1:=by
    change Cpart actual (p:ℂ) (u.1+radius2 actual w.1)=w.1
    unfold Cpart
    rw [map_add,map_add,Z,zero_add,radius_D2 actual _ _ W.1,smul_smul,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num:(2:ℂ)≠0) (scalar_a_ne p)),one_smul]
  refine ⟨f,?_⟩
  apply Prod.ext
  · apply Subtype.ext
    change restMap p f.1=u.1
    rw [restMap_apply,rest,C]
    exact add_sub_cancel_right _ _
  · apply Subtype.ext
    change CMap p f.1=w.1
    rw [CMap_apply,C]

def splitEquiv (b:Bool) (p:ℕ) (hp:0<p):Cube b p≃ₗ[ℂ](HS b (p+1)×MS b (p-1)):=
  LinearEquiv.ofBijective (splitMap b p hp) ⟨split_inj b p hp,split_surj b p hp⟩

theorem cube_finite (b:Bool) (p:ℕ) (hp:0<p):Module.Finite ℂ (Cube b p):=
  Module.Finite.equiv (splitEquiv b p hp).symm

theorem cube_rank_exact (b:Bool) (p:ℕ) (hp:0<p):
    Module.finrank ℂ (Cube b p)=Module.finrank ℂ (MS b (p+1))+
      (Module.finrank ℂ (MS (!b) p)+Module.finrank ℂ (MS b (p-1))) :=by
  have E:=(splitEquiv b p hp).finrank_eq
  rw [Module.finrank_prod,←rank_recursion b p] at E
  omega

end D4FluxActualCubicSpinorRank
#print axioms AdS4CFT3.D4FluxActualCubicSpinorRank.cube_rank_exact
