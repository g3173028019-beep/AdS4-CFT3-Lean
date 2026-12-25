import AdS4CFT3.D4FluxActualCoexactFormLayers
import AdS4CFT3.D4FluxActualC3VectorStarEigen

/-! # Exact ordinary physical KK vector angular multiplicities and low masses

The positive round coexact one- and two-form eigenlayers now
have explicit exact dimensions from the derived all-grade
joint recurrence. Set ℓ=n+1≥1. The one-forms include the
28 round Killing vectors at ℓ=1; the two-form C₃ vector
tower begins with 56 modes at ℓ=1 and λ=15. Their actual
angular Laplace eigenvalues are also checked, and the two-form
star equations give the standard uncoupled C₃ Proca mass
λ/4=15/4 at this first degree. The coupled metric/one-form
vector physics is separate and not inferred from the
one-form angular Laplace equation alone. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualRoundCoexactVectorRanks
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
open D4FluxActualCoexactFormLayers (coexactLayer actual_round_rank_formula eigenvalue actual_source_laplace Source)
open D4FluxActualClosedFormAllGradeDimension (candidate)
open D4FluxActualC3VectorStarEigen (mode)
open D4FluxActualSphericalFormHodgeLaplacian (sphereLap)
open D4FluxActualAmbientExteriorForms (actual)
open D4FluxAmbientFormOscillator (radial)

theorem oneform_multiplicity (n:ℕ):
    (Module.finrank ℂ (coexactLayer n 1):ℚ)=
      ((n:ℚ)+4)^2*(n+1)*(n+3)*(n+5)*(n+7)/60:=by
  rw [actual_round_rank_formula _ _ (by norm_num)]
  change 2*((n:ℚ)+4)^2*(n+1)*(n+3)*(n+5)*(n+7)/120=_
  ring
theorem twoform_multiplicity (n:ℕ):
    (Module.finrank ℂ (coexactLayer n 2):ℚ)=
      ((n:ℚ)+4)^2*(n+1)*(n+2)*(n+6)*(n+7)/24:=by
  rw [actual_round_rank_formula _ _ (by norm_num)]
  change 2*((n:ℚ)+4)^2*(n+1)*(n+2)*(n+6)*(n+7)/48=_
  ring
theorem oneform_lowest:Module.finrank ℂ (coexactLayer 0 1)=28:=by
  have E:=oneform_multiplicity 0
  norm_num at E
  exact_mod_cast E
theorem twoform_lowest:Module.finrank ℂ (coexactLayer 0 2)=56:=by
  have E:=twoform_multiplicity 0
  norm_num at E
  exact_mod_cast E
theorem oneform_first_eigen (T:Source 0 1):sphereLap (radial actual T.1)= (12:ℂ) • radial actual T.1:=by
  have E:=actual_source_laplace 0 1 T
  norm_num [eigenvalue] at E
  exact E
theorem twoform_first_eigen (T:Source 0 2):sphereLap (mode T)= (15:ℂ) • mode T:=by
  rw [mode,actual_source_laplace]
  norm_num [eigenvalue]
theorem twoform_first_mass:((1:ℝ)+2)*(1+4)/4=15/4:=by norm_num
theorem twoform_first_dimension (Δ:ℝ) (h:2≤Δ):
    (Δ-1)*(Δ-2)=15/4↔Δ=7/2:=by
  constructor
  · intro E
    have F:(Δ-7/2)*(Δ+1/2)=0:=by linear_combination E
    rcases mul_eq_zero.mp F with H|H <;>linarith
  · rintro rfl;norm_num
end D4FluxActualRoundCoexactVectorRanks
#print axioms AdS4CFT3.D4FluxActualRoundCoexactVectorRanks.twoform_multiplicity
