import AdS4CFT3.D4FluxPerturbativeFirstLetters
import AdS4CFT3.D4FluxFirstMonopoleIndexCharacter
import AdS4CFT3.D4FluxCompleteIndexVacuum

/-! # Flavor-refined first ordinary-index coefficients at physical weight one

The original zero-flux Haar coefficient at x (twice-grade 2) is
exactly (r+r⁻¹)(s+s⁻¹): the two same-sign sectors are killed by
Gauss projection and the mixed sector contains one color singlet
per pair of flavors. This is already the *whole* weight-one index
for every k>2. At k=2 the magnetic threshold additionally supplies
the two primitive monopole triplets χ₂(r)+χ₂(s), giving ten instead
of four unrefined states at every finite rank N≥1. -/
noncomputable section
namespace AdS4CFT3.D4FluxCompleteIndexWeightOne
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell (Flux loop shell amplitude colorCharge singletPhase)
open D4FluxNonabelianHolonomyShell (division projected)
open D4FluxIndexHaarProjection (Holonomy probability character char_zero cont)
open D4FluxAnyRankResidualWeylIntegral (Color density)
open D4FluxIndexModeSubdeterminants (mask determinant)
open D4FluxPureOrientationIndex (keep vanishes)
open D4FluxUnitaryMesonColorTrace (forward backward oriented singlet)
open D4FluxPerturbativeFirstLetters (character_of_half)
open D4FluxCompleteIndexFiniteSum (full)
open D4FluxRankTwoGroundCharacter (chi)
theorem single_integrates (n d:ℕ) (o:Bool) (r s:ℂ):
    Integrable (fun x:Holonomy (Color n)=>(determinant (d:=d) (keep o) (0:Flux n) 0 r s x).coeff d) (probability (Color n)) := by
  simp_rw [D4FluxIndexModeSubdeterminants.coefficient];apply integrable_finsetSum;intro v _
  exact (D4FluxIndexHaarProjection.integrable _).const_mul _
theorem continuous_meson (n:ℕ) (r s:ℂ):Continuous (fun x:Holonomy (Color n)=>density x*oriented r s x) := by
  have A:Continuous (@forward n):=continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>cont _))
  have B:Continuous (@backward n):=continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>cont _))
  have D:Continuous (@density n):=continuous_finsetProd _ (fun a _=>continuous_const.sub (cont _))
  exact D.mul ((continuous_const.mul A).mul (continuous_const.mul B))
theorem middle (n k:ℕ) (r s:ℂ):projected 2 k (0:Flux (n+1)) 0 r s=(r+r⁻¹)*(s+s⁻¹) := by
  have cal (x:Holonomy (Color (n+1))):
      (loop 2 (0:Flux (n+1)) 0 r s x).coeff 2=
      (determinant (d:=2) (keep true) (0:Flux (n+1)) 0 r s x).coeff 2+
          density x*oriented r s x+(determinant (d:=2) (keep false) (0:Flux (n+1)) 0 r s x).coeff 2:=by
    rw [D4FluxPerturbativeColorPolynomials.second_split]
    simp only [character_of_half,ite_true,Bool.false_eq_true,ite_false,oriented]
  have I:Integrable (fun x:Holonomy (Color (n+1))=>density x*oriented r s x) (probability (Color (n+1))):=
    (continuous_meson _ r s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have J:Integrable (fun x:Holonomy (Color (n+1))=>(determinant (d:=2) (keep true) (0:Flux (n+1)) 0 r s x).coeff 2+density x*oriented r s x) (probability (Color (n+1))):=(single_integrates _ 2 true r s).add I
  unfold projected;simp only [D4FluxIndexPerturbativeWindow.free_phase,char_zero,one_mul,cal]
  rw [integral_add J (single_integrates _ 2 false r s),
    integral_add (single_integrates _ 2 true r s) I,vanishes _ 2 (by decide) true,vanishes _ 2 (by decide) false,zero_add,add_zero]
  simp only [division,D4FluxCompleteIndexVacuum.group_order,←pow_two]
  exact singlet n r s
theorem above_two (n k:ℕ) [NeZero k] (K:2<k) (r s:ℂ):
    full (n+1) k 2 r s=(r+r⁻¹)*(s+s⁻¹) := by rw [D4FluxIndexPerturbativeWindow.perturbative _ _ _ K,middle]
theorem level_two (n:ℕ) (r s:ℂ):
    full (n+1) 2 2 r s=(r+r⁻¹)*(s+s⁻¹)+chi 2 r+chi 2 s := by rw [D4FluxFirstMonopoleIndexCharacter.onset,middle]
theorem unrefined_above (n k:ℕ) [NeZero k] (K:2<k):full (n+1) k 2 1 1=4:=by rw [above_two _ _ K];norm_num
theorem unrefined_two (n:ℕ):full (n+1) 2 2 1 1=10:=by rw [level_two,D4FluxRankTwoGroundCharacter.dimension];norm_num
end AdS4CFT3.D4FluxCompleteIndexWeightOne
#print axioms AdS4CFT3.D4FluxCompleteIndexWeightOne.level_two
#print axioms AdS4CFT3.D4FluxCompleteIndexWeightOne.unrefined_above
