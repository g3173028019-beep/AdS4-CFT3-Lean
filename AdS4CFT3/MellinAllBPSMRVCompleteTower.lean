import AdS4CFT3.MellinAllBPSMRVAbsoluteHead
import AdS4CFT3.MellinAllBPSPhysicalTower
/-!
# Whole infinite finite-energy MRV channel and its two true zeros

The independent exact pole numerator is proportional to U₋(U₋−2)
for every supermultiplet and radial pole, prior to the entire
complex-energy sum. Absolute summability of the original tower
permits factoring the same physical energy polynomial out of all
its infinite poles. We do not interpret Lean's totalized values
on a pole as analytic values, or infer zeros in unrelated crossed
polarizations.
-/
namespace AdS4CFT3.MellinAllBPSMRVCompleteTower
open Finset Filter
open MellinAllBPSExchangeSupport (Weights transmits high)
open MellinAllBPSExchangeResidue (total um radial scale ends kt ku)
open MellinAllBPSChannelKinematics (degree crossedCoefficient)
open MellinBPSAllColorFactorials (level)
open MellinAllChargeMRVQuadratic (rad)
open MellinAllChargeMRVPositiveJacobi (mass)
open MellinAllBPSMRVAbsoluteHead (scalar actual)
open MellinAllBPSPhysicalTower (pole tower convergent)
noncomputable section

def prefactor (N:ℝ) (k:Weights) (p:ℕ):ℝ:=
  scale N k/ends k p*((1+(p:ℝ))/((ku k/2).factorial:ℝ))*
    (4*rad (level k p) (ku k/2) (kt k/2)*
      (mass (level k p) (ku k/2) (kt k/2):ℝ))

theorem separate (N:ℝ) (k:Weights) (p m:ℕ):
    scalar N k p m=prefactor N k p*radial k p m:=by unfold scalar prefactor;ring

def physical_term (N:ℝ) (k:Weights) (p m:ℕ) (s:ℂ) (t u:ℝ):ℂ:=
  (((∑j∈range (degree k+1),crossedCoefficient N k p m 0 j t u):ℝ):ℂ)/(s-pole p m)

theorem term {k:Weights} {p:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (N:ℝ) (m:ℕ) (s:ℂ) (t u:ℝ):
    physical_term N k p m s t u=
      ((prefactor N k p*um k u*(um k u-2):ℝ):ℂ)*MellinAllBPSPhysicalTower.term k p m s:=by
  unfold physical_term;rw [actual ok ev,separate];unfold MellinAllBPSPhysicalTower.term
  push_cast;simp only [div_eq_mul_inv];ring

theorem series {k:Weights} {p:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (N:ℝ) (s:ℂ) (t u:ℝ):
    HasSum (fun m=>physical_term N k p m s t u)
      (((prefactor N k p*um k u*(um k u-2):ℝ):ℂ)*tower k p s):=by
  simpa only [term ok ev] using (convergent ok s).mul_left
    ((prefactor N k p*um k u*(um k u-2):ℝ):ℂ)

def allowed_poles (k:Weights):Finset ℕ:=(range (high k+1)).filter (transmits k)
def full (N:ℝ) (k:Weights) (s:ℂ) (t u:ℝ):ℂ:=
  ∑p∈allowed_poles k,∑'m,physical_term N k p m s t u

theorem original {k:Weights} (ev:(total k)%2=0) (N:ℝ) (s:ℂ) (t u:ℝ):
    full N k s t u=((um k u*(um k u-2):ℝ):ℂ)*
      ∑p∈allowed_poles k,(prefactor N k p:ℂ)*tower k p s:=by
  unfold full;rw [mul_sum]
  apply sum_congr rfl;intro p hp
  rw [(series (mem_filter.mp hp).2 ev N s t u).tsum_eq]
  push_cast;ring

theorem zero {k:Weights} (ev:(total k)%2=0) (N:ℝ) (s:ℂ) (t u:ℝ)
    (H:um k u=0 ∨ um k u=2):full N k s t u=0:=by
  rw [original ev];rcases H with H|H <;> rw [H] <;> norm_num

#print axioms series
#print axioms original
end
end AdS4CFT3.MellinAllBPSMRVCompleteTower
