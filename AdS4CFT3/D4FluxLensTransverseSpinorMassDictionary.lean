import AdS4CFT3.D4FluxActualLensPhysicalMultiplicity
import AdS4CFT3.D4FluxAdS4SpinorIndicialPhysical

/-! # Physical energy and OSp(8|4) labels of complete charged TT modes

The kernel completeness and refined rank have been established in the
actual angular Hilbert space. Here connect those modes to their two
Freund–Rubin spin-1/2 families without a squared-mass sign ambiguity.
The two standard round OSp(8|4) family rows are the explicitly recorded
representation input. The older entire table was not re-elaborated during
this checkpoint; only these two row formulas are used here. Its two appropriate entries have the same
round multiplicity and physical signed-mass energy as the derived
transverse kernel. The lens charge selection restricts the rank but
does not shift the local Freund–Rubin mass. The actual AdS radial
Dirac calculation shows no alternate boundary quantization at any
nonzero TT level. -/
noncomputable section
namespace AdS4CFT3.D4FluxLensTransverseSpinorMassDictionary
open D4FluxRaritaExactPolynomialMultiplicity (signedMass energy signed_branches energies transverseRank)
open D4FluxAdS4SpinorIndicialPhysical (responseExponent sourceExponent normalizable only_response)
open D4FluxRaritaActualTowerRank (Kernel kernel_rank)
open D4FluxLensPhysicalTTCompletion (lensTT lensMode)
open D4FluxActualLensPhysicalMultiplicity (transverseCount actual_negative_count actual_positive_count)
open D4FluxLensProjectedPhysicalKernel (admissible)
open D4FluxWeakTTActualHilbertReduction (BV)

/-- Standard OSp(8|4) spin-1/2 rows 7 and 8 of the archived physical
KK table (Liu–Zhao, arXiv:1609.02558 Table 1).  These row labels
are the physics input, not an inferred highest-weight theorem. -/
def familyLevel (p:ℕ) (positive:Bool):ℕ:=if positive then p else p+1
def familyStart (positive:Bool):ℕ:=if positive then 1 else 2
def familyLabel (p:ℕ) (positive:Bool):ℚ×ℚ×ℚ×ℚ:=
  if positive then ((p:ℚ)-1,1,1,0) else ((p:ℚ)-1,1,0,1)
def familyEnergy (p:ℕ) (positive:Bool):ℚ:=
  ((familyLevel p positive:ℚ)+(if positive then 5 else 7:ℚ))/2
/-- Specialization of the standard SO(8) Weyl dimension product to
the two row labels, keeping the original factors for comparison. -/
def weyl (w:ℚ×ℚ×ℚ×ℚ):ℚ:=
  let a:=w.1; let b:=w.2.1; let c:=w.2.2.1; let d:=w.2.2.2
  (a+1)*(b+1)*(c+1)*(d+1)*(a+b+2)*(b+c+2)*(b+d+2)*
  (a+b+c+3)*(a+b+d+3)*(b+c+d+3)*(a+b+c+d+4)*(a+2*b+c+d+5)/4320
theorem positive_family (p:ℕ) (hp:0<p):
    familyStart true≤familyLevel p true ∧
    energy p true=familyEnergy p true∧
    weyl (familyLabel p true)=transverseRank p:=by
  refine ⟨?_,?_,?_⟩
  · simp [familyStart,familyLevel];omega
  · rw [(energies p (by positivity)).1]
    simp [familyEnergy,familyLevel] <;>push_cast <;>ring
  · simp [weyl,familyLabel,transverseRank]
    ring
theorem negative_family (p:ℕ) (hp:0<p):
    familyStart false≤familyLevel p false ∧
    energy p false=familyEnergy p false∧
    weyl (familyLabel p false)=transverseRank p:=by
  refine ⟨?_,?_,?_⟩
  · simp [familyStart,familyLevel];omega
  · rw [(energies p (by positivity)).2]
    simp [familyEnergy,familyLevel] <;>push_cast <;>ring
  · simp [weyl,familyLabel,transverseRank]
    ring
theorem mass_outside_window (p:ℕ) (hp:0<p) (s:Bool):
    (1/2:ℝ)<abs ((signedMass p s:ℚ):ℝ):=by
  have hb:=signed_branches (p:ℚ)
  have h1:(1:ℚ)≤(p:ℚ):=by exact_mod_cast hp
  cases s
  · rw [hb.2]
    have H:(0:ℚ)≤((p:ℚ)+5)/2:=by positivity
    rw [abs_of_nonneg (by exact_mod_cast H)]
    push_cast
    have P:(1:ℝ)≤(p:ℝ):=by exact_mod_cast hp
    linarith
  · rw [hb.1]
    have H:(0:ℚ)≤((p:ℚ)+2)/2:=by positivity
    rw [show -( (p:ℚ)+2)/2= -(((p:ℚ)+2)/2) by ring]
    push_cast
    rw [abs_neg,abs_of_nonneg (by positivity)]
    have P:(1:ℝ)≤(p:ℝ):=by exact_mod_cast hp
    linarith
theorem normalizability (p:ℕ) (hp:0<p) (s:Bool):
    normalizable (responseExponent ((signedMass p s:ℚ):ℝ))∧
      ¬normalizable (sourceExponent ((signedMass p s:ℚ):ℝ)) :=
  only_response (mass_outside_window p hp s).le
theorem response_energy (p:ℕ) (s:Bool):
    responseExponent ((signedMass p s:ℚ):ℝ)=((energy p s:ℚ):ℝ):=by
  unfold responseExponent energy
  push_cast <;>rfl

theorem positive_lens_dictionary {k p:ℕ} (hk:0<k) (hp:0<p) (m:ℤ) (b:Bool):
    Module.finrank ℂ ↥(BV b (p,true)⊓lensTT k m b)=transverseCount (admissible k m) (!b) p∧
    energy p true=familyEnergy p true∧
    normalizable (responseExponent ((signedMass p true:ℚ):ℝ))∧
      ¬normalizable (sourceExponent ((signedMass p true:ℚ):ℝ)):=by
  exact ⟨actual_positive_count hk hp m b,(positive_family p hp).2.1,normalizability p hp true⟩
theorem negative_lens_dictionary {k p:ℕ} (hk:0<k) (hp:0<p) (m:ℤ) (b:Bool):
    Module.finrank ℂ ↥(BV b (p,false)⊓lensTT k m b)=transverseCount (admissible k m) b p∧
    energy p false=familyEnergy p false∧
    normalizable (responseExponent ((signedMass p false:ℚ):ℝ))∧
      ¬normalizable (sourceExponent ((signedMass p false:ℚ):ℝ)):=by
  exact ⟨actual_negative_count hk hp m b,(negative_family p hp).2.1,normalizability p hp false⟩
end D4FluxLensTransverseSpinorMassDictionary
#print axioms AdS4CFT3.D4FluxLensTransverseSpinorMassDictionary.positive_lens_dictionary
#print axioms AdS4CFT3.D4FluxLensTransverseSpinorMassDictionary.negative_lens_dictionary
