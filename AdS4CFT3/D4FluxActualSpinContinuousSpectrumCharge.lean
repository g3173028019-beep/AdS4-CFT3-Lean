import AdS4CFT3.D4FluxActualSpinDeckFieldAction
import AdS4CFT3.D4FluxActualScalarChargeCubicDictionary
import AdS4CFT3.D4FluxActualSpinDeckDiracCovariance

/-! # Exact continuous Hopf charge of the actual Weyl angular fields

Deck selection at one finite k is a congruence, not a continuous
charge equality. Use the genuine scalar coefficient character
theorem for every angle, together with the spin lift and faithful
homogeneous sphere restriction. The result identifies the total
integer charge of each nonzero coefficient of an ordinary harmonic
Weyl field, and not just its weight modulo k. Both actual Cartesian
Dirac and normal slash preserve this full continuous character.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinContinuousSpectrumCharge
open D4FluxActualSpinDeckFieldAction (fieldTurn eval_rotated)
open D4FluxActualScalarChargeCubicDictionary (exact_actual_charge phase_distinguishes)
open D4FluxActualScalarSpinChargeCoupling (charged)
open D4FluxActualSpinNullCharacter (toNull)
open D4FluxActualSpinDeckDiracCovariance (dirac_physical slash_physical)
open D4FluxActualSpinHarmonicDeckRank (selectedField)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualFermionCentralCharacter (character fockWeight)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem scalar_component)
open D4FluxActualTensorVectorHarmonic (H_mem h_smul)
open D4FluxActualTensorChargeIsolation (phase_shift)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualFormCircleCharacter (phase angle phase_add_charge)
open D4FluxActualScalarWeakLensTower (scalar_harmonic_equiv)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere eval_injective)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D slash)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

def totalCharged (q:ℤ) (f:F):Prop:=
  ∀t:ℝ,∀c:Bool,∀s:Ket,polyRotate t (f c s)=phase (q-fockWeight c s) t • f c s

theorem coefficient_character (q:ℤ) (f:F):
    totalCharged q f↔charged q (toNull f):=by
  constructor
  · intro H c s e E
    have A:∀t:ℝ,polyRotate t (f c s)=phase (q-fockWeight c s) t • f c s:=
      fun t=>H t c s
    have B: D4FluxActualScalarChargeCubicDictionary.WeightSupport (q-fockWeight c s)
        (D4FluxActualNullCoframeTransform.polynomialInverse (f c s)):=
      (exact_actual_charge _ _).mp A
    have C:=B e E
    unfold character
    omega
  · intro H t c s
    apply (exact_actual_charge _ _).mpr ?_ t
    intro e E
    have Q:=H c s e E
    unfold character at Q
    omega

theorem forward_field {b:Bool} {q:ℤ} {f:F} (H:totalCharged q f)
    (t:ℝ) (n:Sphere) (s:Ket):
    fieldTurn b t (evaluated b f) n s=phase q t*evaluated b f s n:=by
  unfold fieldTurn evaluated
  rw [←eval_rotated,H t b s,map_smul,ContinuousMap.smul_apply,smul_eq_mul,←mul_assoc,←phase_add_charge]
  rw [show fockWeight b s+(q-fockWeight b s)=q by omega]

theorem converse_field {b:Bool} {p:ℕ} {q:ℤ} {f:F} (hf:f∈HS b p)
    (E:∀t:ℝ,∀n:Sphere,∀s:Ket,fieldTurn b t (evaluated b f) n s=
      phase q t*evaluated b f s n):totalCharged q f:=by
  have H:=(HS_mem b p f).mp hf
  intro t c s
  by_cases J:c=b
  · subst c
    have A:=(H_mem p _).mp (scalar_component p f H.1 b s)
    have U:=scalar_harmonic_equiv t A
    have V:=h_smul (phase (q-fockWeight b s) t) A
    apply eval_injective ((homogeneous_iff _ _).mp U.1) ((homogeneous_iff _ _).mp V.1)
    intro n
    have W:=E t n s
    unfold fieldTurn evaluated at W
    rw [←eval_rotated] at W
    have Q:evalPoly (polyRotate t (f b s)) n=
        phase (q-fockWeight b s) t*evalPoly (f b s) n:=
      (phase_shift (E:=ℂ) (fockWeight b s) q t _ _).mp W
    rw [←eval_apply,←eval_apply,map_smul,ContinuousMap.smul_apply,smul_eq_mul,Q]
  · rw [H.2 c J s,map_zero,smul_zero]

theorem actual_full_circle_iff {b:Bool} {p:ℕ} {q:ℤ} {f:F} (hf:f∈HS b p):
    charged q (toNull f)↔∀t:ℝ,∀n:Sphere,∀s:Ket,
      fieldTurn b t (evaluated b f) n s=phase q t*evaluated b f s n:=by
  rw [←coefficient_character]
  exact ⟨forward_field,converse_field hf⟩

theorem charge_implies_all_deck {q:ℤ} {f:F} (h:totalCharged q f):
    ∀k:ℕ,0<k→selectedField k q f:=fun k _=>h (angle k)

theorem int_all_dvd_zero (r:ℤ) (H:∀k:ℕ,0<k→(k:ℤ)∣r):r=0:=by
  have E:=H (r.natAbs+1) (by omega)
  by_contra N
  have W:=Int.natAbs_dvd_natAbs.mpr E
  simp only [Int.natAbs_natCast] at W
  have T:=Nat.le_of_dvd (Int.natAbs_pos.mpr N) W
  omega

/-- Taking every finite deck order is sufficient to recover an actual
    fixed continuous integer character: one chosen order is not. -/
theorem all_deck_implies_charge {q:ℤ} {f:F}
    (h:∀k:ℕ,0<k→selectedField k q f):totalCharged q f:=by
  apply (coefficient_character q f).mpr
  intro c s e E
  have T:∀k:ℕ,0<k→(k:ℤ)∣character c s e-q:=by
    intro k hk
    have W:=(D4FluxActualSpinNullCharacter.selected_physical_iff hk q f).mp (h k hk)
    exact W c s e E
  have Z:=int_all_dvd_zero _ T
  omega

theorem actual_D_charge {q:ℤ} {f:F} (h:totalCharged q f):
    totalCharged q (D actual f):=by
  apply all_deck_implies_charge
  intro k hk
  exact dirac_physical hk (charge_implies_all_deck h k hk)

theorem actual_slash_charge {q:ℤ} {f:F} (h:totalCharged q f):
    totalCharged q (slash actual f):=by
  apply all_deck_implies_charge
  intro k hk
  exact slash_physical hk (charge_implies_all_deck h k hk)

end D4FluxActualSpinContinuousSpectrumCharge
#print axioms AdS4CFT3.D4FluxActualSpinContinuousSpectrumCharge.actual_full_circle_iff
#print axioms AdS4CFT3.D4FluxActualSpinContinuousSpectrumCharge.actual_D_charge
