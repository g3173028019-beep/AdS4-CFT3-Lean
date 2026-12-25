import AdS4CFT3.D4FluxActualScalarWeakLensTower
import AdS4CFT3.D4FluxActualFiniteChargeSubspaceDecomposition
import AdS4CFT3.D4FluxActualSignedChargeDecomposition
import AdS4CFT3.D4FluxActualTensorHarmonicCoordinates

/-! # Genuine Haar scalar lens multiplicity from actual graded harmonic sources
The degree-zero exterior polynomial harmonic source and the actual
Haar scalar layer are linearly isomorphic. Restriction intertwines
the genuine Hopf pullback, so actual twisted lens multiplicities
are the finite residue sum of the already proven charged harmonic
polynomial ranks. The same scalar source counting is reused by
the rank-two tensor shifted-coordinate formula. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarLensRanks
open D4FluxAmbientFormOscillator (Axis degree euler)
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualTensorPolynomialTT (scalarEmbed scalarHarmonic)
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualFormCircleCharacter (circle angle phase)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxActualFormChargeProjection (project project_euler project_degree project_lap)
open D4FluxActualChargedHarmonicRank (harmon harmonic_charge_rank)
open D4FluxActualFiniteChargeSubspaceDecomposition (deck deck_mem supported residues exact_deck_rank)
open D4FluxActualSignedChargeDecomposition (grade_support euler_support tensor_bound)
open D4FluxActualNullFormGradedShell (ShellLabel)
open D4FluxActualFormHarmonicRank (harmonic_finite)
set_option backward.isDefEq.respectTransparency false

open D4FluxActualScalarWeakLensTower (lens scalar_circle scalarRep_turn)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarHaar_rep scalarEmbed_of_grade_zero)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_injective_hom)
open D4FluxActualHaarDeckProjection (equivariant_mem)
open D4FluxActualHaarFormCircleAction (turn_restrict turn)
open D4FluxActualAmbientFormEvaluation (coeff)
def scalarWindow (n:ℕ):Finset ℤ:=Finset.Icc (-(n:ℤ)) (n:ℤ)
theorem harmonic_project (n:ℕ) (q:ℤ) {T:Form} (h:T∈harmonic actual (n:ℂ) 0):
    project q T∈harmonic actual (n:ℂ) 0:=by
  have E:=(harmonic_mem actual _ _ _).mp h
  apply (harmonic_mem actual _ _ _).mpr
  exact ⟨⟨by rw [←project_euler,E.1.1,map_smul],by rw [←project_degree,E.1.2,map_smul]⟩,
    by rw [←project_lap,E.2,map_zero]⟩
theorem harmonic_supported (n:ℕ) {T:Form} (h:T∈harmonic actual (n:ℂ) 0):
    supported (scalarWindow n) T:=by
  intro i hi
  have E:=(harmonic_mem actual _ _ _).mp h
  have N:=euler_support (n:=n) E.1.1 hi
  have G:=grade_support (p:=0) (by simpa using E.1.2) hi
  have K:=tensor_bound i
  rw [N,G] at K
  norm_num at K
  exact Finset.mem_Icc.mpr (abs_le.mp K)

def source (n k:ℕ) (m:ℤ):Submodule ℂ Form:=deck (harmonic actual (n:ℂ) 0) k m
theorem source_rank (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):
    Module.finrank ℂ (source n k m)=∑q∈residues (scalarWindow n) k m,
      (Fintype.card (ShellLabel n 0 q)-if n<2 then 0 else Fintype.card (ShellLabel (n-2) 0 q)):=by
  letI : Module.Finite ℂ (harmonic actual (n:ℂ) 0) := by
    have F:=harmonic_finite n 0
    rw [Nat.cast_zero] at F
    exact F
  rw [source,exact_deck_rank (harmonic actual (n:ℂ) 0) (scalarWindow n) k m hk
      (fun q T hT=>harmonic_project n q hT) (fun T hT=>harmonic_supported n hT)]
  apply Finset.sum_congr rfl
  intro q _
  have E:=harmonic_charge_rank n 0 q
  unfold harmon at E
  rw [Nat.cast_zero] at E
  exact E
theorem source_grade (n k:ℕ) (m:ℤ) (T:source n k m):degree actual T.1=0:=by
  simpa using ((harmonic_mem actual _ _ _).mp T.2.1).1.2
theorem source_hom (n k:ℕ) (m:ℤ) (T:source n k m):
    euler actual T.1=(n:ℂ) • T.1:=((harmonic_mem actual _ _ _).mp T.2.1).1.1
def sourceRep (n k:ℕ) (m:ℤ):source n k m→ₗ[ℂ]lens n k m where
  toFun T:=⟨restrict 0 T.1,by
    have G:=scalarEmbed_of_grade_zero (source_grade n k m T)
    refine ⟨(scalarHaar_rep n _).mpr ⟨coeff ∅ T.1,?_,?_⟩,?_⟩
    · exact (D4FluxActualTensorHaarHarmonicLayers.scalar_harmonic_embed _ _).mpr (by rw [G];exact T.2.1)
    · change restrict 0 (scalarEmbed (coeff ∅ T.1))=restrict 0 T.1
      rw [G]
    · apply (equivariant_mem _ _ _ _).mpr
      rw [turn_restrict 0 _ (by simp [source_grade n k m T]),((deck_mem _ _ _ _).mp T.2).2,map_smul]⟩
  map_add' T U:=Subtype.ext (map_add (restrict 0) T.1 U.1)
  map_smul' a T:=Subtype.ext (map_smul (restrict 0) a T.1)
theorem sourceRep_inj (n k:ℕ) (m:ℤ):Function.Injective (sourceRep n k m):=by
  intro T U E
  apply Subtype.ext
  exact restrict_injective_hom n 0 (source_hom n k m T) (source_hom n k m U)
    (by simp [source_grade n k m T]) (by simp [source_grade n k m U]) (congrArg Subtype.val E)
theorem sourceRep_surj (n k:ℕ) (m:ℤ):Function.Surjective (sourceRep n k m):=by
  intro v
  obtain ⟨f,hf,E⟩:=(scalarHaar_rep n v.1).mp v.2.1
  have H:scalarEmbed f∈harmonic actual (n:ℂ) 0:=
    (D4FluxActualTensorHaarHarmonicLayers.scalar_harmonic_embed _ _).mp hf
  have D:scalarEmbed f∈source n k m:=by
    apply (deck_mem _ _ _ _).mpr
    refine ⟨H,?_⟩
    have G:turn 0 (angle k) (scalarRep f)=phase m (angle k) • scalarRep f:=by
      rw [E]
      exact (equivariant_mem _ _ _ _).mp v.2.2
    rw [scalarRep_turn,←map_smul] at G
    have Q:D4FluxActualTensorPolynomialTT.scalarHarmonic n (polyRotate (angle k) f):=
      D4FluxActualScalarWeakLensTower.scalar_harmonic_equiv _ hf
    have W:scalarHarmonic n (phase m (angle k) • f):=h_smul _ hf
    have C:=D4FluxActualTensorHaarHarmonicLayers.scalarRep_injective_hom Q.1 W.1 G
    rw [scalar_circle,C,map_smul]
  exact ⟨⟨scalarEmbed f,D⟩,Subtype.ext E⟩
def scalarLensEquiv (n k:ℕ) (m:ℤ):source n k m≃ₗ[ℂ]lens n k m:=
  LinearEquiv.ofBijective (sourceRep n k m) ⟨sourceRep_inj n k m,sourceRep_surj n k m⟩
theorem actual_scalar_lens_rank (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):
    Module.finrank ℂ (lens n k m)=∑q∈residues (scalarWindow n) k m,
      (Fintype.card (ShellLabel n 0 q)-if n<2 then 0 else Fintype.card (ShellLabel (n-2) 0 q)):=by
  rw [←(scalarLensEquiv n k m).finrank_eq]
  exact source_rank n hk m
end AdS4CFT3.D4FluxActualScalarLensRanks
#print axioms AdS4CFT3.D4FluxActualScalarLensRanks.actual_scalar_lens_rank
