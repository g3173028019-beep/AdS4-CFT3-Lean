import AdS4CFT3.D4FluxActualClosedFormAllGradeDimension
import AdS4CFT3.D4FluxAmbientHelicityReflectionRank
import AdS4CFT3.D4FluxActualTangentThreeCurlConverse

/-! # Exact actual signed three-form polynomial multiplicity at every level

The independently derived joint form rank is the sum of both
Hodge helicity ranks; simultaneous orientation reflection is
an actual linear equivalence of the two spaces. Consequently
each complete signed curl layer has precisely the standard
degree-six multiplicity polynomial, obtained from the true
ambient differential/radial complex rather than an assumed
SO(8) dimension. The actual radial curl equivalence transports
this exact rank to the complete homogeneous tangent eigenspace. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormPhysicalHelicityRank
open D4FluxActualAmbientExteriorForms (actual)
open D4FluxActualClosedMiddleFormSplit (middle signed signed_mem)
open D4FluxActualFormHomogeneousShellRank (closed_finite)
open D4FluxAmbientHelicityReflectionRank (equal_rank half_total)
open D4FluxActualClosedFormRankRecurrence (jointRank)
open D4FluxActualClosedFormAllGradeDimension (middle_rank)
open D4FluxActualTangentThreeCurlConverse (curlEigenspace exactCurlLayer)

instance middle_finite (n:ℕ):Module.Finite ℂ (middle n):=closed_finite n 4
instance signed_finite (n:ℕ) (heavy:Bool):Module.Finite ℂ (signed n heavy):=by
  have H:signed n heavy ≤ middle n:=fun T h=>((signed_mem _ _ _).mp h).1
  exact Submodule.finiteDimensional_of_le H
def sphereMultiplicity (n:ℕ):ℚ:=((n:ℚ)+1)*(n+2)*(n+3)*(n+5)*(n+6)*(n+7)/36
theorem signed_rank (n:ℕ) (heavy:Bool):(Module.finrank ℂ (signed n heavy):ℚ)=sphereMultiplicity n:=by
  have A:=congrArg (fun k:ℕ=>(k:ℚ)) (half_total n)
  change (jointRank n 4:ℚ)=((2*Module.finrank ℂ (signed n false):ℕ):ℚ) at A
  push_cast at A
  have B:=middle_rank n
  unfold sphereMultiplicity
  cases heavy
  · linarith
  · rw [←equal_rank]
    linarith
theorem true_curl_rank (n:ℕ) (heavy:Bool):
    (Module.finrank ℂ (curlEigenspace n heavy):ℚ)=sphereMultiplicity n:=by
  rw [←(exactCurlLayer n heavy).finrank_eq,signed_rank]
theorem ground (heavy:Bool):Module.finrank ℂ (signed 0 heavy)=35:=by
  have E:=signed_rank 0 heavy
  norm_num [sphereMultiplicity] at E
  exact_mod_cast E
theorem first (heavy:Bool):Module.finrank ℂ (signed 1 heavy)=224:=by
  have E:=signed_rank 1 heavy
  norm_num [sphereMultiplicity] at E
  exact_mod_cast E
end D4FluxActualFormPhysicalHelicityRank
#print axioms AdS4CFT3.D4FluxActualFormPhysicalHelicityRank.true_curl_rank
