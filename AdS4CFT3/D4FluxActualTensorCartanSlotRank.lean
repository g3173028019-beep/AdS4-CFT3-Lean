import AdS4CFT3.D4FluxActualTensorCartanRankSequence
import AdS4CFT3.D4FluxActualTensorChargedCoordinates

/-! # Exact true harmonic vector and symmetric tensor four-slot character product

The actual invertible null coframe and real harmonicity
preservation turn each true vector weight into eight shifted
scalar four-character sectors. The actual symmetric tensor
has one copy of the shifted scalar sector for every genuine
unordered null coframe pair. This works for every joint
finite character without needing finite-degree isolation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanSlotRank
open D4FluxActualTensorCartanPhysicalActions
open D4FluxActualTensorCartanRankSequence (hs hv ht htt actual_TT_joint_rank)
open D4FluxActualTensorCartanReynolds (jointFixed joint_mem)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn actual_plane_vector_read)
open D4FluxActualTensorCartanPlaneAction (tensorPlaneTurn actual_plane_tensor_read)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualTensorChargedCoordinates (vCoords tCoords tNullEquiv)
open D4FluxActualTensorChargeIsolation (phase_shift)
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorNullCoordinates (read read_sym vCoordinates VRead)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualOrderedPairLinearAlgebra (Upper)
open D4FluxActualFormCircleCharacter (phase angle)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def vectorShift (q:Fin 4→ℤ) (i:Axis):Fin 4→ℤ:=fun a=>q a-slotPlaneWeight a i
def tensorShift (q:Fin 4→ℤ) (ij:Axis×Axis):Fin 4→ℤ:=fun a=>q a-(slotPlaneWeight a ij.1+slotPlaneWeight a ij.2)

theorem actual_vector_joint_character (n k:ℕ) (q:Fin 4→ℤ) (v:V n):
    v∈jointFixed (vectorHarmFour n) k q↔∀i:Axis,
      vCoords n v i∈jointFixed (scalarHarmFour n) k (vectorShift q i):=by
  constructor
  · intro E i
    apply (joint_mem _ _ _ _).mpr
    intro a
    apply (fixed_character _ _ _ _).mpr
    apply Subtype.ext
    have F:=congrArg (fun v:V n=>VRead v.1 i)
      ((fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp E a))
    change VRead (vectorPlaneTurn a (angle k) v.1) i=VRead (phase (q a) (angle k) • v.1) i at F
    rw [actual_plane_vector_read,show VRead (phase (q a) (angle k) • v.1)=phase (q a) (angle k) • VRead v.1 from
      map_smul vCoordinates _ _] at F
    exact (phase_shift _ _ _ _ _).mp F
  · intro E
    apply (joint_mem _ _ _ _).mpr
    intro a
    apply (fixed_character _ _ _ _).mpr
    apply Subtype.ext
    apply D4FluxActualTensorHopfGroup.VRead_inj
    funext i
    change VRead (vectorPlaneTurn a (angle k) v.1) i=VRead (phase (q a) (angle k) • v.1) i
    rw [actual_plane_vector_read,show VRead (phase (q a) (angle k) • v.1)=phase (q a) (angle k) • VRead v.1 from
      map_smul vCoordinates _ _]
    exact (phase_shift _ _ _ _ _).mpr (congrArg Subtype.val ((fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp (E i) a)))

theorem actual_tensor_joint_character (n k:ℕ) (q:Fin 4→ℤ) (T:SH n):
    T∈jointFixed (symHarmFour n) k q↔∀p:Upper Axis,
      tCoords n T p∈jointFixed (scalarHarmFour n) k (tensorShift q p.1):=by
  constructor
  · intro E p
    apply (joint_mem _ _ _ _).mpr
    intro a
    apply (fixed_character _ _ _ _).mpr
    apply Subtype.ext
    have F:=congrArg (fun U:SH n=>read U.1 p.1)
      ((fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp E a))
    change read (tensorPlaneTurn a (angle k) T.1) p.1=read (phase (q a) (angle k) • T.1) p.1 at F
    rw [actual_plane_tensor_read,show read (phase (q a) (angle k) • T.1)=phase (q a) (angle k) • read T.1 from
      congrArg Subtype.val (map_smul (tNullEquiv n) _ T)] at F
    exact (phase_shift _ _ _ _ _).mp F
  · intro E
    apply (joint_mem _ _ _ _).mpr
    intro a
    apply (fixed_character _ _ _ _).mpr
    apply Subtype.ext
    apply D4FluxActualTensorHopfGroup.read_inj
    funext ij
    rcases ij with ⟨i,j⟩
    change read (tensorPlaneTurn a (angle k) T.1) (i,j)=read (phase (q a) (angle k) • T.1) (i,j)
    rw [actual_plane_tensor_read,show read (phase (q a) (angle k) • T.1)=phase (q a) (angle k) • read T.1 from
      congrArg Subtype.val (map_smul (tNullEquiv n) _ T)]
    apply (phase_shift _ _ _ _ _).mpr
    by_cases H:i≤j
    · exact congrArg Subtype.val ((fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp (E ⟨(i,j),H⟩) a))
    · rw [read_sym T.2.2 i j,add_comm (slotPlaneWeight a i)]
      exact congrArg Subtype.val ((fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp
        (E ⟨(j,i),le_of_lt (lt_of_not_ge H)⟩) a))

def vectorJointEquiv (n k:ℕ) (q:Fin 4→ℤ):
    jointFixed (vectorHarmFour n) k q≃ₗ[ℂ](∀i:Axis,jointFixed (scalarHarmFour n) k (vectorShift q i)) where
  toFun v i:=⟨vCoords n v.1 i,(actual_vector_joint_character n k q v.1).mp v.2 i⟩
  invFun f:=⟨(vCoords n).symm (fun i=>(f i).1),(actual_vector_joint_character _ _ _ _).mpr (by simp only [LinearEquiv.apply_symm_apply];exact fun i=>(f i).2)⟩
  left_inv v:=Subtype.ext ((vCoords n).symm_apply_apply v.1)
  right_inv f:=by funext i;exact Subtype.ext (congrFun ((vCoords n).apply_symm_apply (fun i=>(f i).1)) i)
  map_add' v w:=by funext i;exact Subtype.ext (congrFun (map_add (vCoords n) v.1 w.1) i)
  map_smul' a v:=by funext i;exact Subtype.ext (congrFun (map_smul (vCoords n) a v.1) i)

def tensorJointEquiv (n k:ℕ) (q:Fin 4→ℤ):
    jointFixed (symHarmFour n) k q≃ₗ[ℂ](∀p:Upper Axis,jointFixed (scalarHarmFour n) k (tensorShift q p.1)) where
  toFun T p:=⟨tCoords n T.1 p,(actual_tensor_joint_character n k q T.1).mp T.2 p⟩
  invFun f:=⟨(tCoords n).symm (fun p=>(f p).1),(actual_tensor_joint_character _ _ _ _).mpr (by simp only [LinearEquiv.apply_symm_apply];exact fun p=>(f p).2)⟩
  left_inv T:=Subtype.ext ((tCoords n).symm_apply_apply T.1)
  right_inv f:=by funext p;exact Subtype.ext (congrFun ((tCoords n).apply_symm_apply (fun p=>(f p).1)) p)
  map_add' T U:=by funext p;exact Subtype.ext (congrFun (map_add (tCoords n) T.1 U.1) p)
  map_smul' a T:=by funext p;exact Subtype.ext (congrFun (map_smul (tCoords n) a T.1) p)

local instance :Fintype (Upper Axis):=inferInstanceAs (Fintype {p:Axis×Axis//p.1≤p.2})

theorem vector_joint_rank (n k:ℕ) (q:Fin 4→ℤ):
    hv n k q=∑i:Axis,hs n k (vectorShift q i):=by
  rw [hv,(vectorJointEquiv n k q).finrank_eq,Module.finrank_pi_fintype] <;>rfl

theorem tensor_joint_rank (n k:ℕ) (q:Fin 4→ℤ):
    ht n k q=∑p:Upper Axis,hs n k (tensorShift q p.1):=by
  rw [ht,(tensorJointEquiv n k q).finrank_eq,Module.finrank_pi_fintype] <;>rfl

theorem actual_TT_shifted_joint_rank (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    htt n k q+(∑i:Axis,hs (n+1) k (vectorShift q i))+(∑i:Axis,hs (n+3) k (vectorShift q i))=
      ∑p:Upper Axis,hs (n+2) k (tensorShift q p.1):=by
  rw [←vector_joint_rank,←vector_joint_rank,←tensor_joint_rank]
  exact actual_TT_joint_rank n hk q

end D4FluxActualTensorCartanSlotRank
#print axioms AdS4CFT3.D4FluxActualTensorCartanSlotRank.actual_TT_shifted_joint_rank
