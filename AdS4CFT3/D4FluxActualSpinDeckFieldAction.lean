import AdS4CFT3.D4FluxActualSpinHarmonicDeckRank
import AdS4CFT3.D4FluxActualScalarSpinNormIntertwiner
import AdS4CFT3.D4FluxActualTensorNullScalarWeights

/-! # Actual finite harmonic-spinor deck character equals the sphere action

The spin lift of the real Hopf sphere homeomorphism multiplies
each Fock component by its occupation phase. The coefficient
sector selected by all shifted scalar deck conditions is
therefore exactly the actual homogeneous physical sphere field
sector, not only a formal null label selection. The converse
uses faithful restriction of homogeneous harmonics to the real
sphere. This formulation works for every finite cyclic
quotient and any specified equivariant character m. Only the
standard and admissible alternate lift choices are interpreted
as ordinary spin structures.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinDeckFieldAction
open D4FluxActualSpinHarmonicDeckRank (selectedField harmonicDeck harmonicDeck_mem)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem scalar_component)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualRealScalarSpinGradientNorm (Field)
open D4FluxActualTensorChargeIsolation (phase_shift)
open D4FluxActualFormHopfPullback (hopf polyRotate polyRotate_eval)
open D4FluxActualFormCircleCharacter (phase angle phase_add_charge)
open D4FluxActualScalarWeakLensTower (scalar_harmonic_equiv)
open D4FluxActualTensorVectorHarmonic (H_mem h_smul)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify eval_injective)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

def fieldTurn (b:Bool) (t:ℝ) (v:Field) (n:Sphere) (s:Ket):ℂ:=
  phase (fockWeight b s) t * v s (hopf t n)

theorem eval_rotated (t:ℝ) (f:D4FluxRaritaActualPolynomialOps.P) (n:Sphere):
    evalPoly (polyRotate t f) n=evalPoly f (hopf t n):=by
  rw [eval_apply,eval_apply,polyRotate_eval]

theorem forward_deck {b:Bool} {k:ℕ} {m:ℤ} {f:F} (H:selectedField k m f)
    (n:Sphere) (s:Ket):
    fieldTurn b (angle k) (evaluated b f) n s=phase m (angle k)*evaluated b f s n:=by
  unfold fieldTurn evaluated
  rw [←eval_rotated,H b s,map_smul,ContinuousMap.smul_apply,smul_eq_mul,←mul_assoc,←phase_add_charge]
  rw [show fockWeight b s+(m-fockWeight b s)=m by omega]

theorem converse_harmonic_deck {b:Bool} {p k:ℕ} {m:ℤ} {f:F}
    (hf:f∈HS b p)
    (E:∀n:Sphere,∀s:Ket,fieldTurn b (angle k) (evaluated b f) n s=
      phase m (angle k)*evaluated b f s n):selectedField k m f:=by
  have H:=(HS_mem b p f).mp hf
  intro c s
  by_cases J:c=b
  · subst c
    have A:=(H_mem p _).mp (scalar_component p f H.1 b s)
    have U:=scalar_harmonic_equiv (angle k) A
    have V:=h_smul (phase (m-fockWeight b s) (angle k)) A
    apply eval_injective ((homogeneous_iff _ _).mp U.1) ((homogeneous_iff _ _).mp V.1)
    intro n
    have W:=E n s
    unfold fieldTurn evaluated at W
    rw [←eval_rotated] at W
    have Q:evalPoly (polyRotate (angle k) (f b s)) n=
        phase (m-fockWeight b s) (angle k)*evalPoly (f b s) n:=
      (phase_shift (E:=ℂ) (fockWeight b s) m (angle k) _ _).mp W
    rw [←eval_apply,←eval_apply,map_smul,ContinuousMap.smul_apply,smul_eq_mul,Q]
  · rw [H.2 c J s,map_zero,smul_zero]

theorem exact_field_character {b:Bool} {p k:ℕ} {m:ℤ} {f:F} (hf:f∈HS b p):
    f∈harmonicDeck b p k m↔
      ∀n:Sphere,∀s:Ket,fieldTurn b (angle k) (evaluated b f) n s=
        phase m (angle k)*evaluated b f s n:=by
  constructor
  · intro h
    exact forward_deck ((harmonicDeck_mem b p k m f).mp h).2
  · intro H
    exact (harmonicDeck_mem b p k m f).mpr ⟨hf,converse_harmonic_deck hf H⟩

end D4FluxActualSpinDeckFieldAction
#print axioms AdS4CFT3.D4FluxActualSpinDeckFieldAction.exact_field_character
