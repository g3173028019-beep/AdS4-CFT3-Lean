import AdS4CFT3.D4FluxActualTensorNullScalarWeights

/-! # Actual scalar harmonic charge isolation from fine cyclic residues -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorChargeIsolation
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic (h_sum h_smul)
open D4FluxActualTensorHaarHarmonicLayers (scalar_harmonic_embed)
open D4FluxActualScalarLensRanks (scalarWindow harmonic_supported)
open D4FluxActualScalarWeakLensTower (scalar_circle)
open D4FluxActualNullCoframeTransform (nullTensorBasis weight)
open D4FluxActualNullFormBasisCharge (tensorWeight)
open D4FluxActualFormCircleCharacter (circle circle_coeff phase phase_add_charge actual_deck_character angle)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualHaarDeckProjection (phase_reciprocal)
open D4FluxActualTensorHighestHopfCharacter (tensorTurn)
open D4FluxActualTensorNullCoordinates (read write read_formula read_write write_read)
open D4FluxActualTensorNullHopfCharacter (read_turn)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

theorem scalar_deck_exactWeight {n k:ℕ} {m:ℤ} (hk:0<k) (hm:(n:ℤ)+|m|<(k:ℤ))
    {f:P} (hf:scalarHarmonic n f) (he:polyRotate (angle k) f=phase m (angle k) • f)
    (i:D4FluxActualNullFormGradedShell.Index) (hi:nullTensorBasis.repr (scalarEmbed f) i≠0):
    tensorWeight i.1 i.2=m:=by
  have H:=harmonic_supported n ((scalar_harmonic_embed n f).mp hf)
  have D:circle (angle k) (scalarEmbed f)=phase m (angle k) • scalarEmbed f:=by
    rw [scalar_circle,he,map_smul]
  have Q:= (actual_deck_character hk m (scalarEmbed f)).mp D
  obtain ⟨E1,E2⟩:=Finset.mem_Icc.mp (H i hi)
  obtain ⟨M1,M2⟩:=abs_le.mp (le_rfl : |m|≤|m|)
  have D:=Q i hi
  have A:|tensorWeight i.1 i.2-m|<(k:ℤ):=abs_lt.mpr ⟨by omega,by omega⟩
  have N:(Int.natAbs (tensorWeight i.1 i.2-m):ℤ)<(Int.natAbs (k:ℤ):ℤ):=by
    simpa only [Int.natCast_natAbs,abs_of_nonneg (by positivity : (0:ℤ)≤k)] using A
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs D (by exact_mod_cast N))

set_option maxHeartbeats 160000 in
theorem scalar_isolated {n k:ℕ} {m:ℤ} (hk:0<k) (hm:(n:ℤ)+|m|<(k:ℤ))
    {f:P} (hf:scalarHarmonic n f) (he:polyRotate (angle k) f=phase m (angle k) • f):
    ∀t:ℝ,polyRotate t f=phase m t • f:=by
  intro t
  apply scalarEmbed_inj
  rw [←scalar_circle,map_smul]
  apply nullTensorBasis.repr.injective
  ext i
  rw [circle_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul]
  by_cases hi:nullTensorBasis.repr (scalarEmbed f) i=0
  · simp [hi]
  · rw [scalar_deck_exactWeight hk hm hf he i hi]

theorem scalar_character_outside_zero {n:ℕ} {m:ℤ} {f:P} (hf:scalarHarmonic n f)
    (hm:(n:ℤ) < |m|) (he:∀t:ℝ,polyRotate t f=phase m t • f):f=0:=by
  let k:ℕ:=n+m.natAbs+1
  have K:0<k:=by unfold k;omega
  have B:(n:ℤ)+|m|<(k:ℤ):=by
    unfold k
    simp only [Nat.cast_add,Int.natCast_natAbs,Nat.cast_one]
    omega
  apply scalarEmbed_inj
  rw [map_zero]
  apply nullTensorBasis.repr.injective
  ext i
  change nullTensorBasis.repr (scalarEmbed f) i=0
  by_contra H
  have W:=scalar_deck_exactWeight K B hf (he (angle k)) i H
  have E:=Finset.mem_Icc.mp (harmonic_supported n ((scalar_harmonic_embed n f).mp hf) i H)
  rw [W] at E
  exact (not_lt_of_ge (abs_le.mpr E)) hm

end AdS4CFT3.D4FluxActualTensorChargeIsolation
#print axioms AdS4CFT3.D4FluxActualTensorChargeIsolation.scalar_isolated
