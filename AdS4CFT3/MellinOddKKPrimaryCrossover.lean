import AdS4CFT3.MellinOddGravityLeading
import AdS4CFT3.MellinOddKKPrimaryExactProfile
/-!
# Bridge to the archived leading-twist primary
The heavy upstream Barnes and collinear descent is an existing endpoint,
not redone here. No new OPE, charge-separation, or joint-limit axiom is used.
-/
namespace AdS4CFT3.MellinOddKKPrimaryCrossover
open Filter Real
open MellinOddKKWallisEnvelope (box)
open MellinOddKKPrimaryExactProfile (normalization)
open scoped Topology
noncomputable section

theorem poch (n : ℕ) (z : ℚ) :
    MellinOddKKPrimaryExactProfile.R n z=MellinOddGravityJetQ.R n z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [MellinOddKKPrimaryExactProfile.R,MellinOddGravityJetQ.R,ih]

theorem closed (b J : ℕ) : MellinOddGravityLeadingNorm.C b J =
    MellinOddKKPrimaryExactProfile.C b J := by
  simp only [MellinOddKKPrimaryExactProfile.C,MellinOddGravityLeadingNorm.C,poch]

theorem physical_envelope (b : ℕ) (g : ℕ → ℝ)
    (H : MellinOddGravityLeading.Collinear b g) (ℓ : ℕ) :
    box (1/4) (2*ℓ) (b+1) ≤ (g (2*ℓ)/(normalization b:ℝ))^2 ∧
    (g (2*ℓ)/(normalization b:ℝ))^2 ≤ box (1/3) (2*ℓ) (b+1) := by
  rw [(MellinOddGravityLeading.all_spins b g H ℓ).1,closed]
  simpa only [Rat.cast_div] using MellinOddKKPrimaryExactProfile.finite_coefficient b (2*ℓ)

theorem continuum {b ℓ : ℕ → ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hJ : Tendsto (fun k => 2*ℓ k) atTop atTop)
    (h : Tendsto (fun k => ((b k+1:ℕ):ℝ) / ((2*ℓ k:ℕ):ℝ)) atTop (𝓝 t))
    (g : ℕ → ℕ → ℝ) (H : ∀ k, MellinOddGravityLeading.Collinear (b k) (g k)) :
    Tendsto (fun k => g k (2*ℓ k) / (normalization (b k):ℝ))
      atTop (𝓝 (sqrt (1/(1+t)))) := by
  apply (MellinOddKKPrimaryExactProfile.continuum ht hJ h).congr; intro k
  rw [(MellinOddGravityLeading.all_spins (b k) (g k) (H k) (ℓ k)).1,closed,Rat.cast_div]

#print axioms physical_envelope
#print axioms continuum
end
end AdS4CFT3.MellinOddKKPrimaryCrossover
