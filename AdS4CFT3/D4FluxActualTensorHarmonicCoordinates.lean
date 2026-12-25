import AdS4CFT3.D4FluxActualTensorVectorHarmonic
import AdS4CFT3.D4FluxActualFormHarmonicRank
import AdS4CFT3.D4FluxActualOrderedPairLinearAlgebra

/-! # Finite coefficient coordinates for actual homogeneous harmonic tensors

The scalar harmonic submodule is linearly isomorphic to the
true grade-zero exterior harmonic polynomial forms. Ordinary
vector harmonics are eight copies of it, and symmetric tensor
harmonics are 36 copies, using genuine ordered pair coordinates.
These dimensions are thus derived before imposing either
transverse or tracefree constraints. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHarmonicCoordinates
open D4FluxAmbientFormOscillator (Axis degree)
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualAmbientFormEvaluation (coeff)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorHaarHarmonicLayers (scalarEmbed_of_grade_zero)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxActualFormHarmonicRank (harmonic_finite scalar_harmonic_formula)
open D4FluxActualOrderedPairLinearAlgebra (Upper)

set_option backward.isDefEq.respectTransparency false

def scalarEquiv (n:ℕ):H n≃ₗ[ℂ]harmonic actual (n:ℂ) 0 where
  toFun f:=⟨scalarEmbed f.1,f.2⟩
  invFun v:=⟨coeff ∅ v.1,by
    have G:degree actual v.1=0:=by simpa using ((harmonic_mem actual _ _ _).mp v.2).1.2
    change scalarEmbed (coeff ∅ v.1)∈harmonic actual (n:ℂ) 0
    rw [scalarEmbed_of_grade_zero G]
    exact v.2⟩
  left_inv f:=Subtype.ext (scalarEmbed_coeff f.1)
  right_inv v:=Subtype.ext (scalarEmbed_of_grade_zero (by simpa using ((harmonic_mem actual _ _ _).mp v.2).1.2))
  map_add' _ _:=Subtype.ext (map_add scalarEmbed _ _)
  map_smul' _ _:=Subtype.ext (map_smul scalarEmbed _ _)

instance scalar_finite (n:ℕ):Module.Finite ℂ (H n):=by
  letI:Module.Finite ℂ (harmonic actual (n:ℂ) 0):=by
    have F:=harmonic_finite n 0
    rw [Nat.cast_zero] at F
    exact F
  exact Module.Finite.equiv (scalarEquiv n).symm
def hdim (n:ℕ):ℕ:=Module.finrank ℂ (H n)
theorem hdim_formula (n:ℕ):hdim n=(n+7).choose 7-(n+5).choose 7:=by
  rw [hdim,(scalarEquiv n).finrank_eq]
  have E:=scalar_harmonic_formula n 0
  rw [Nat.cast_zero,Nat.choose_zero_right,mul_one] at E
  exact E

def vectorEquiv (n:ℕ):V n≃ₗ[ℂ](Axis→H n) where
  toFun v i:=⟨v.1 i,((H_mem _ _).mpr ((V_mem _ _).mp v.2 i))⟩
  invFun v:=⟨fun i=>(v i).1,(V_mem _ _).mpr (fun i=>(H_mem _ _).mp (v i).2)⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
instance vector_finite (n:ℕ):Module.Finite ℂ (V n):=
  Module.Finite.of_injective (vectorEquiv n).toLinearMap (vectorEquiv n).injective
theorem vector_rank (n:ℕ):Module.finrank ℂ (V n)=8*hdim n:=by
  rw [(vectorEquiv n).finrank_eq,Module.finrank_pi_fintype]
  simp [hdim]

def SH (n:ℕ):Submodule ℂ Field where
  carrier:={T|tensorHarmonic n T∧symmetric T}
  zero_mem':=⟨fun _=>h_zero n,fun _ _=>rfl⟩
  add_mem':=by
    intro T U hT hU
    exact ⟨fun i=>h_add (hT.1 i) (hU.1 i),fun i j=>by
      change T (i,j)+U (i,j)=T (j,i)+U (j,i)
      rw [hT.2 i j,hU.2 i j]⟩
  smul_mem':=by
    intro a T hT
    exact ⟨fun i=>h_smul a (hT.1 i),fun i j=>by
      change a • T (i,j)=a • T (j,i)
      rw [hT.2 i j]⟩
def symRead (n:ℕ) (T:SH n) (p:Upper Axis):H n:=
  ⟨T.1 p.1,(H_mem _ _).mpr (T.2.1 p.1)⟩
def symWrite (n:ℕ) (f:Upper Axis→H n):SH n:=by
  let T:Field:=fun ij=>if h : ij.1 ≤ ij.2 then (f ⟨ij,h⟩).1 else
    (f ⟨(ij.2,ij.1),le_of_lt (lt_of_not_ge h)⟩).1
  refine ⟨T,?_⟩
  refine ⟨?_,?_⟩
  · intro i
    unfold T
    split
    · exact (H_mem _ _).mp (f _).2
    · exact (H_mem _ _).mp (f _).2
  · intro i j
    unfold T
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h.le,not_le_of_gt h]
    · rfl
    · simp [h.le,not_le_of_gt h]
theorem symWrite_read (n:ℕ) (T:SH n):symWrite n (symRead n T)=T:=by
  apply Subtype.ext
  funext p
  rcases p with ⟨i,j⟩
  change (if h : i ≤ j then T.1 (i,j) else T.1 (j,i))=T.1 (i,j)
  split
  · rfl
  · exact (T.2.2 i j).symm
theorem symRead_write (n:ℕ) (f:Upper Axis→H n):symRead n (symWrite n f)=f:=by
  funext p
  apply Subtype.ext
  change (if h : p.1.1 ≤ p.1.2 then (f ⟨p.1,h⟩).1 else _)=(f p).1
  rw [dif_pos p.2]
  rcases p with ⟨p,h⟩
  rfl
def symTensorEquiv (n:ℕ):SH n≃ₗ[ℂ](Upper Axis→H n) where
  toFun:=symRead n
  invFun:=symWrite n
  left_inv:=symWrite_read n
  right_inv:=symRead_write n
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
local instance :Fintype (Upper Axis):=inferInstanceAs (Fintype {p:Axis×Axis//p.1≤p.2})
instance SH_finite (n:ℕ):Module.Finite ℂ (SH n):=
  Module.Finite.of_injective (symTensorEquiv n).toLinearMap (symTensorEquiv n).injective
theorem upper_card:Fintype.card (Upper Axis)=36:=by decide
theorem SH_rank (n:ℕ):Module.finrank ℂ (SH n)=36*hdim n:=by
  rw [(symTensorEquiv n).finrank_eq,Module.finrank_pi_fintype]
  simp [hdim,upper_card]
end D4FluxActualTensorHarmonicCoordinates
#print axioms AdS4CFT3.D4FluxActualTensorHarmonicCoordinates.SH_rank
