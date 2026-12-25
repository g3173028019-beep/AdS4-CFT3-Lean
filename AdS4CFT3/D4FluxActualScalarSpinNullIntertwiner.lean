import AdS4CFT3.D4FluxActualScalarSpinChargeCoupling
import AdS4CFT3.D4FluxActualFermionNullCentralRanks
import AdS4CFT3.D4FluxRaritaHopfPolynomialProjection

/-! # Charge-preserving true angular Fischer intertwiner in null coordinates

Transport the actual Cartesian two-term harmonic spinor
split through the prior checked invertible null-coordinate
polynomial transformation. Both the null Dirac derivative
and null normal slash preserve the actual spinor total
charge. Therefore the lowered and upper monogenic
coefficients inherit exactly the polarization-added
deck character; this applies equally to neutral and
alternate-lift Killing polarizations.

This module joins the new direct product-charge theorem
and two-term Fischer theorem with the previous true
geometric Clifford coordinate intertwiners. It is an
angular necessary local supersymmetric compatibility,
not a full interacting SUSY Ward identity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarSpinNullIntertwiner
open D4FluxActualScalarSpinChargeCoupling (scalarResidue spinResidue polarization_residue)
open D4FluxActualScalarSpinHarmonicCoupling (polarize polarize_apply Spin scalar_spin_harmonic)
open D4FluxActualDiracLaplacianFischer (lower upper lower_mono upper_mono)
open D4FluxActualFermionNullCentralRanks (same_character)
open D4FluxRaritaHopfPolynomialCharge (selected totalWeight)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_apply nullD D_intertwiner)
open D4FluxRaritaHopfPolynomialCoordinates (substitute substitute_C)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxRaritaHopfPolynomialCharge (nullSlash)
open D4FluxRaritaHopfPolynomialSlash (slash_intertwiner)
open D4FluxRaritaHopfPolynomialCharge (D_preserves slash_preserves)
open D4FluxRaritaHopfPolynomialFischer (selected_smul selected_sub)
open D4FluxRaritaActualPolynomialOps (F P actual)
open D4FluxRaritaWeylCliffordAlgebra (D slash)
set_option backward.isDefEq.respectTransparency false

def residuePred (k:ℕ) (m:ℤ) (q:ℤ):Prop:=(k:ℤ)∣q-m
instance (k:ℕ) (m:ℤ):DecidablePred (residuePred k m):=fun q=>inferInstanceAs (Decidable ((k:ℤ)∣q-m))

theorem genuine_polarized_selection {k:ℕ} {m r:ℤ} {f:P} {η:Spin}
    (hf:scalarResidue k m f) (hη:spinResidue k r η):
    selected (residuePred k (m+r)) (polarize η f):=by
  intro c s e E
  unfold residuePred
  rw [same_character]
  exact polarization_residue hf hη c s e E

def nullLower (n:ℕ) (f:F):F:=(8+2*(n:ℂ))⁻¹ • nullD f
def nullUpper (n:ℕ) (f:F):F:=f-nullSlash (nullLower n f)
theorem lower_intertwiner (n:ℕ) (f:F):
    liftSubst (nullLower n f)=lower actual (n:ℂ) (liftSubst f):=by
  rw [nullLower,map_smul,←D_intertwiner]
  rfl
theorem upper_intertwiner (n:ℕ) (f:F):
    liftSubst (nullUpper n f)=upper actual (n:ℂ) (liftSubst f):=by
  rw [nullUpper,map_sub,←slash_intertwiner,lower_intertwiner]
  rfl

theorem lower_selected (P:ℤ→Prop) (n:ℕ) {f:F} (H:selected P f):
    selected P (nullLower n f):=
  selected_smul P _ (D_preserves P _ H) _
theorem upper_selected (P:ℤ→Prop) (n:ℕ) {f:F} (H:selected P f):
    selected P (nullUpper n f):=
  selected_sub P _ _ H (slash_preserves P _ (lower_selected P n H))

theorem both_lens_sectors (n k:ℕ) (m r:ℤ) (f:P) (η:Spin)
    (hf:scalarResidue k m f) (hη:spinResidue k r η):
    selected (residuePred k (m+r)) (nullLower n (polarize η f)) ∧
    selected (residuePred k (m+r)) (nullUpper n (polarize η f)):=by
  have H:=genuine_polarized_selection hf hη
  exact ⟨lower_selected _ n H,upper_selected _ n H⟩

theorem polarization_lift (f:P) (η:Spin):
    liftSubst (polarize η f)=polarize η (substitute f):=by
  funext c s
  rw [lift_apply,polarize_apply,map_mul,substitute_C,polarize_apply]

theorem physical_mono_pair (n k:ℕ) (m r:ℤ) (f:P) (η:Spin)
    (hf:scalarHarmonic (n+1) (substitute f))
    (hq:scalarResidue k m f) (hη:spinResidue k r η):
    mono actual ((n:ℂ)+1) (liftSubst (nullUpper n (polarize η f)))∧
    mono actual (n:ℂ) (liftSubst (nullLower n (polarize η f)))∧
    selected (residuePred k (m+r)) (nullUpper n (polarize η f))∧
    selected (residuePred k (m+r)) (nullLower n (polarize η f)):=by
  have H:=scalar_spin_harmonic hf η
  rw [Nat.cast_succ] at H
  have NZ:8+2*(n:ℂ)≠0:=by exact_mod_cast (by omega:8+2*n≠0)
  have Q:=both_lens_sectors n k m r f η hq hη
  rw [upper_intertwiner,lower_intertwiner,polarization_lift]
  exact ⟨upper_mono H NZ,lower_mono H,Q.2,Q.1⟩

end D4FluxActualScalarSpinNullIntertwiner
#print axioms AdS4CFT3.D4FluxActualScalarSpinNullIntertwiner.both_lens_sectors
