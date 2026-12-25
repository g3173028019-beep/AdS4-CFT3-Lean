import AdS4CFT3.D4FluxActualTensorChargedRankSequence
import AdS4CFT3.D4FluxActualTensorNullScalarWeights

/-! # Genuine null-coordinate decomposition of vector/tensor residue ranks

A vector coordinate in null slot i has total character equal
to its scalar coefficient character plus weight(i); a symmetric
tensor coordinate in slots i,j adds both weights. Actual
null-basis inversion preserves harmonicity and symmetry.
Thus the finite deck eigenspaces of these true harmonic
polynomial modules are precisely products of the shifted
scalar deck eigenspaces. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorChargedCoordinates
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualTensorNullCoordinates
open D4FluxActualTensorNullHopfCharacter
open D4FluxActualTensorExactReynolds
open D4FluxActualTensorChargedRankSequence
open D4FluxActualNullCoframeTransform (weight)
open D4FluxActualOrderedPairLinearAlgebra (Upper)
open D4FluxActualFormCircleCharacter (phase phase_add_charge angle)
open D4FluxActualHaarDeckProjection (phase_reciprocal)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualTensorHighestHopfCharacter (tensorTurn vTurn)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

theorem vread_h {n:ℕ} {v:VecField} (h:vH n v):vH n (VRead v):=by
  intro i
  unfold VRead
  apply h_sum;intro a _
  rw [←smul_eq_C_mul]
  exact h_smul _ (h a)
theorem vwrite_h {n:ℕ} {v:VecField} (h:vH n v):vH n (VWrite v):=by
  intro i
  unfold VWrite
  apply h_sum;intro a _
  rw [←smul_eq_C_mul]
  exact h_smul _ (h a)
theorem read_h {n:ℕ} {T:Field} (h:tensorHarmonic n T):tensorHarmonic n (read T):=
  D4FluxActualTensorChargeIsolation.read_harmonic h
theorem write_h {n:ℕ} {T:Field} (h:tensorHarmonic n T):tensorHarmonic n (write T):=by
  rintro ⟨i,j⟩
  rw [write_formula]
  apply h_sum;intro a _
  apply h_sum;intro b _
  rw [←smul_eq_C_mul]
  exact h_smul _ (h (a,b))

def vNullEquiv (n:ℕ):V n≃ₗ[ℂ]V n where
  toFun v:=⟨VRead v.1,(V_mem _ _).mpr (vread_h ((V_mem _ _).mp v.2))⟩
  invFun v:=⟨VWrite v.1,(V_mem _ _).mpr (vwrite_h ((V_mem _ _).mp v.2))⟩
  left_inv v:=Subtype.ext (VWrite_read v.1)
  right_inv v:=Subtype.ext (VRead_write v.1)
  map_add' v w:=Subtype.ext (map_add vCoordinates v.1 w.1)
  map_smul' a v:=Subtype.ext (map_smul vCoordinates a v.1)
def tNullEquiv (n:ℕ):SH n≃ₗ[ℂ]SH n where
  toFun T:=⟨read T.1,⟨read_h T.2.1,read_sym T.2.2⟩⟩
  invFun T:=⟨write T.1,⟨write_h T.2.1,write_sym T.2.2⟩⟩
  left_inv T:=Subtype.ext (write_read T.1)
  right_inv T:=Subtype.ext (read_write T.1)
  map_add' T U:=Subtype.ext (by
    funext ij
    rcases ij with ⟨i,j⟩
    change read (T.1+U.1) (i,j)=read T.1 (i,j)+read U.1 (i,j)
    simp only [read_formula,Pi.add_apply,mul_add,Finset.sum_add_distrib])
  map_smul' a T:=Subtype.ext (D4FluxActualTensorChargeIsolation.read_smul a T.1)

open D4FluxActualTensorChargeIsolation (phase_shift)
def vCoords (n:ℕ):V n≃ₗ[ℂ](Axis→H n):=(vNullEquiv n).trans (vectorEquiv n)
def tCoords (n:ℕ):SH n≃ₗ[ℂ](Upper Axis→H n):=(tNullEquiv n).trans (symTensorEquiv n)
theorem v_character (n k:ℕ) (m:ℤ) (v:V n):
    v∈fixed (vectorAction n) k m↔∀i:Axis,vCoords n v i∈fixed (scalarAction n) k (m-weight i):=by
  rw [fixed_character]
  constructor
  · intro E i
    apply (fixed_character _ _ _ _).mpr
    apply Subtype.ext
    have F:=congrArg (fun v:V n=>VRead v.1 i) E
    change VRead (vTurn (angle k) v.1) i=VRead (phase m (angle k) • v.1) i at F
    rw [vread_turn,show VRead (phase m (angle k) • v.1)=phase m (angle k) • VRead v.1 from
      map_smul vCoordinates _ _] at F
    exact (phase_shift _ _ _ _ _).mp F
  · intro E
    apply Subtype.ext
    apply D4FluxActualTensorHopfGroup.VRead_inj
    funext i
    change VRead (vTurn (angle k) v.1) i=VRead (phase m (angle k) • v.1) i
    rw [vread_turn,show VRead (phase m (angle k) • v.1)=phase m (angle k) • VRead v.1 from
      map_smul vCoordinates _ _]
    exact (phase_shift _ _ _ _ _).mpr (congrArg Subtype.val ((fixed_character _ _ _ _).mp (E i)))
theorem t_character (n k:ℕ) (m:ℤ) (T:SH n):
    T∈fixed (symAction n) k m↔∀p:Upper Axis,
      tCoords n T p∈fixed (scalarAction n) k (m-(weight p.1.1+weight p.1.2)):=by
  rw [fixed_character]
  constructor
  · intro E p
    apply (fixed_character _ _ _ _).mpr
    apply Subtype.ext
    have F:=congrArg (fun U:SH n=>read U.1 p.1) E
    change read (tensorTurn (angle k) T.1) p.1=read (phase m (angle k) • T.1) p.1 at F
    rw [read_turn,show read (phase m (angle k) • T.1)=phase m (angle k) • read T.1 from
      congrArg Subtype.val (map_smul (tNullEquiv n) _ T)] at F
    exact (phase_shift _ _ _ _ _).mp F
  · intro E
    apply Subtype.ext
    apply D4FluxActualTensorHopfGroup.read_inj
    funext ij
    rcases ij with ⟨i,j⟩
    change read (tensorTurn (angle k) T.1) (i,j)=read (phase m (angle k) • T.1) (i,j)
    rw [read_turn,show read (phase m (angle k) • T.1)=phase m (angle k) • read T.1 from
      congrArg Subtype.val (map_smul (tNullEquiv n) _ T)]
    apply (phase_shift _ _ _ _ _).mpr
    by_cases H:i≤j
    · exact congrArg Subtype.val ((fixed_character _ _ _ _).mp (E ⟨(i,j),H⟩))
    · rw [read_sym T.2.2 i j,add_comm (weight i)]
      exact congrArg Subtype.val ((fixed_character _ _ _ _).mp (E ⟨(j,i),le_of_lt (lt_of_not_ge H)⟩))

def vectorFixedEquiv (n k:ℕ) (m:ℤ):
    fixed (vectorAction n) k m≃ₗ[ℂ](∀i:Axis,fixed (scalarAction n) k (m-weight i)) where
  toFun v i:=⟨vCoords n v.1 i,(v_character n k m v.1).mp v.2 i⟩
  invFun f:=⟨(vCoords n).symm (fun i=>(f i).1),(v_character _ _ _ _).mpr (by simp only [LinearEquiv.apply_symm_apply];exact fun i=>(f i).2)⟩
  left_inv v:=Subtype.ext ((vCoords n).symm_apply_apply v.1)
  right_inv f:=by funext i;exact Subtype.ext (congrFun ((vCoords n).apply_symm_apply (fun i=>(f i).1)) i)
  map_add' v w:=by
    funext i
    exact Subtype.ext (congrFun (map_add (vCoords n) v.1 w.1) i)
  map_smul' a v:=by
    funext i
    exact Subtype.ext (congrFun (map_smul (vCoords n) a v.1) i)
def symmetricFixedEquiv (n k:ℕ) (m:ℤ):
    fixed (symAction n) k m≃ₗ[ℂ](∀p:Upper Axis,fixed (scalarAction n) k (m-(weight p.1.1+weight p.1.2))) where
  toFun T p:=⟨tCoords n T.1 p,(t_character n k m T.1).mp T.2 p⟩
  invFun f:=⟨(tCoords n).symm (fun p=>(f p).1),(t_character _ _ _ _).mpr (by simp only [LinearEquiv.apply_symm_apply];exact fun p=>(f p).2)⟩
  left_inv T:=Subtype.ext ((tCoords n).symm_apply_apply T.1)
  right_inv f:=by funext p;exact Subtype.ext (congrFun ((tCoords n).apply_symm_apply (fun p=>(f p).1)) p)
  map_add' T U:=by
    funext p
    exact Subtype.ext (congrFun (map_add (tCoords n) T.1 U.1) p)
  map_smul' a T:=by
    funext p
    exact Subtype.ext (congrFun (map_smul (tCoords n) a T.1) p)

local instance :Fintype (Upper Axis):=inferInstanceAs (Fintype {p:Axis×Axis//p.1≤p.2})
theorem vector_fixed_rank (n k:ℕ) (m:ℤ):hv n k m=∑i:Axis,hs n k (m-weight i):=by
  rw [hv,(vectorFixedEquiv n k m).finrank_eq,Module.finrank_pi_fintype] <;> rfl
theorem symmetric_fixed_rank (n k:ℕ) (m:ℤ):
    ht n k m=∑p:Upper Axis,hs n k (m-(weight p.1.1+weight p.1.2)):=by
  rw [ht,(symmetricFixedEquiv n k m).finrank_eq,Module.finrank_pi_fintype] <;> rfl
end D4FluxActualTensorChargedCoordinates
#print axioms AdS4CFT3.D4FluxActualTensorChargedCoordinates.symmetric_fixed_rank
