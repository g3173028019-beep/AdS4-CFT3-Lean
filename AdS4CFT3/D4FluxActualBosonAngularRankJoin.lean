import AdS4CFT3.D4FluxActualTensorRoundMultiplicity
import AdS4CFT3.D4FluxActualRoundCoexactVectorRanks
import AdS4CFT3.D4FluxActualHaarCompleteCurlSpectrum
import AdS4CFT3.D4FluxActualFormPhysicalHelicityRank

/-! # Genuine round angular ranks for all bosonic Kaluza--Klein channels

The actual scalar, coexact one- and two-form, signed coexact
three-form and internal TT tensor Haar layers have independently
proved weak closures and exact finite ranks. This module gathers
their genuine dimensions into one set of physical coefficient
spaces, without defining them as the dimensions of the proposed
SO(8) table representations. Scalar restriction is an exact
linear bijection from its true harmonic polynomial source.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualBosonAngularRankJoin
open D4FluxActualTensorVectorHarmonic (H H_mem)
open D4FluxActualTensorHarmonicCoordinates (hdim)
open D4FluxActualTensorRoundMultiplicity (scalar_poly_rank round_tensor_rank)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarHaar_rep scalarRep_injective_hom)
open D4FluxActualHaarHarmonicOrthogonality (layer)
open D4FluxActualCoexactFormLayers (coexactLayer)
open D4FluxActualHaarCompleteCurlSpectrum (signedLayer all_signed_rank)
open D4FluxActualFormPhysicalHelicityRank (sphereMultiplicity signed_rank)
open D4FluxActualWeakTensorTTCompleteness (physical physical_low_zero)
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly)
open D4FluxActualRoundCoexactVectorRanks (oneform_multiplicity twoform_multiplicity)

def scalarRestrict (n:ℕ):H n→ₗ[ℂ]layer 0 n where
  toFun f:=⟨scalarRep f.1,(scalarHaar_rep n _).mpr ⟨f.1,(H_mem _ _).mp f.2,rfl⟩⟩
  map_add' f g:=Subtype.ext (map_add scalarRep f.1 g.1)
  map_smul' a f:=Subtype.ext (map_smul scalarRep a f.1)
theorem scalarRestrict_inj (n:ℕ):Function.Injective (scalarRestrict n):=by
  intro f g h
  apply Subtype.ext
  exact scalarRep_injective_hom ((H_mem _ _).mp f.2).1 ((H_mem _ _).mp g.2).1 (congrArg Subtype.val h)
theorem scalarRestrict_surj (n:ℕ):Function.Surjective (scalarRestrict n):=by
  intro v
  obtain ⟨f,hf,E⟩:=(scalarHaar_rep n v.1).mp v.2
  exact ⟨⟨f,(H_mem _ _).mpr hf⟩,Subtype.ext E⟩
def scalarEquiv (n:ℕ):H n≃ₗ[ℂ]layer 0 n:=
  LinearEquiv.ofBijective (scalarRestrict n) ⟨scalarRestrict_inj n,scalarRestrict_surj n⟩

def scalar (n:ℕ):ℚ:=Module.finrank ℂ (layer 0 n)
def coOne (n:ℕ):ℚ:=Module.finrank ℂ (coexactLayer n 1)
def coTwo (n:ℕ):ℚ:=Module.finrank ℂ (coexactLayer n 2)
def coThree (n:ℕ) (heavy:Bool):ℚ:=Module.finrank ℂ (signedLayer n heavy)
def tensor (n:ℕ):ℚ:=Module.finrank ℂ (physical n)
theorem scalar_formula (n:ℕ):scalar n=harmonicPoly n:=by
  rw [scalar,←(scalarEquiv n).finrank_eq]
  exact scalar_poly_rank n
theorem one_formula (n:ℕ):coOne n=((n:ℚ)+4)^2*(n+1)*(n+3)*(n+5)*(n+7)/60:=
  oneform_multiplicity n
theorem two_formula (n:ℕ):coTwo n=((n:ℚ)+4)^2*(n+1)*(n+2)*(n+6)*(n+7)/24:=
  twoform_multiplicity n
theorem three_formula (n:ℕ) (heavy:Bool):coThree n heavy=sphereMultiplicity n:=by
  rw [coThree,all_signed_rank]
  exact signed_rank n heavy
theorem tensor_formula (n:ℕ):tensor (n+2)=
    ((n:ℚ)+1)*((n:ℚ)+4)*((n:ℚ)+5)^2*((n:ℚ)+6)*((n:ℚ)+9)/18:=
  round_tensor_rank n
theorem tensor_low {n:ℕ} (h:n<2):tensor n=0:=by
  rw [tensor,physical_low_zero n h,finrank_bot,Nat.cast_zero]
end AdS4CFT3.D4FluxActualBosonAngularRankJoin
#print axioms AdS4CFT3.D4FluxActualBosonAngularRankJoin.scalar_formula
