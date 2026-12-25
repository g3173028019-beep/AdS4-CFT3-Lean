import AdS4CFT3.DiskQESAngularStatePositiveModeComplete
import AdS4CFT3.DiskQESAngularActualModeSqrtEnergySummable

/-!
# Ordinary true L² state force yields summable actual state mode heights
For the true measured positive state responses, the actual
q² energy bound is controlled by the genuinely measured
source phase energy. The exact physical product Fourier
Parseval theorem for the supplied L² state source therefore
makes the q² weighted response energy summable. Summing
square roots gives an actual uniform height envelope; no
extra angular derivative regularity of the state is
assumed, unlike the nonlinear divergence source.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_mode_pair_energy_summable {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2)
    (v w : ℕ+→ℝ→ℝ)
    (V : ∀q:ℕ+,ClosedMeasuredStateMode q.val (weakPointwiseCosMoment F q.val 0)
      (weakPointwiseCosMoment (periodicHeightOperator H P (periodicHeightForce H P F)) q.val 0)
      (weakPointwiseCosMoment (weakUnweightedR (periodicHeightForce H P F).1) q.val 0) (v q))
    (W : ∀q:ℕ+,ClosedMeasuredStateMode q.val (weakPointwiseCosMoment F q.val (0-π/2))
      (weakPointwiseCosMoment (periodicHeightOperator H P (periodicHeightForce H P F)) q.val (0-π/2))
      (weakPointwiseCosMoment (weakUnweightedR (periodicHeightForce H P F).1) q.val (0-π/2)) (w q)):
    Summable (fun q:ℕ+=>(q.val:ℝ)^2*(actualStateModeEnergy q.val (v q)+actualStateModeEnergy q.val (w q))) := by
  have A:Summable (fun q:ℕ+=>∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity F (q.val:ℤ) t):=
    (actual_physical_product_parseval (Lp.memLp F)).summable.comp_injective (fun i j E=>Subtype.ext (Int.ofNat.inj E))
  apply Summable.of_nonneg_of_le (fun q=>mul_nonneg (sq_nonneg _) (add_nonneg (V q).energyNonneg (W q).energyNonneg)) _
    (A.mul_left (1/4))
  intro q
  have C:IntegrableOn (fun t=>(weakPointwiseCosMoment F q.val 0 t)^2) (Ioo (0:ℝ) 1) volume:=actual_cos_mode_L2 (Lp.memLp F) q.val 0
  have D:IntegrableOn (fun t=>(weakPointwiseCosMoment F q.val (0-π/2) t)^2) (Ioo (0:ℝ) 1) volume:=
    actual_cos_mode_L2 (Lp.memLp F) q.val (0-π/2)
  change (q.val:ℝ)^2*(actualStateModeEnergy q.val (v q)+actualStateModeEnergy q.val (w q))≤
    (1/4)*(∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity F (q.val:ℤ) t)
  rw [physical_signed_density_nat,actual_global_sin_moment_eq_cos,integral_add C D]
  have X: (q.val:ℝ)^2*actualStateModeEnergy q.val (v q)≤(1/4)*(∫t in Ioo (0:ℝ) 1,(weakPointwiseCosMoment F q.val 0 t)^2):=
    (V q).sourceEnergyBound
  have Y:(q.val:ℝ)^2*actualStateModeEnergy q.val (w q)≤(1/4)*(∫t in Ioo (0:ℝ) 1,(weakPointwiseCosMoment F q.val (0-π/2) t)^2):=
    (W q).sourceEnergyBound
  nlinarith only [X,Y]

theorem actual_state_mode_pair_sqrt_summable {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2)
    (v w : ℕ+→ℝ→ℝ)
    (V : ∀q:ℕ+,ClosedMeasuredStateMode q.val (weakPointwiseCosMoment F q.val 0)
      (weakPointwiseCosMoment (periodicHeightOperator H P (periodicHeightForce H P F)) q.val 0)
      (weakPointwiseCosMoment (weakUnweightedR (periodicHeightForce H P F).1) q.val 0) (v q))
    (W : ∀q:ℕ+,ClosedMeasuredStateMode q.val (weakPointwiseCosMoment F q.val (0-π/2))
      (weakPointwiseCosMoment (periodicHeightOperator H P (periodicHeightForce H P F)) q.val (0-π/2))
      (weakPointwiseCosMoment (weakUnweightedR (periodicHeightForce H P F).1) q.val (0-π/2)) (w q)):
    Summable (fun q:ℕ+=>sqrt (actualStateModeEnergy q.val (v q))+sqrt (actualStateModeEnergy q.val (w q))) :=
  positive_frequency_pair_sqrt_energy_summable _ _ (fun q=>(V q).energyNonneg) (fun q=>(W q).energyNonneg)
    (actual_state_mode_pair_energy_summable H P F v w V W)

#print axioms actual_state_mode_pair_sqrt_summable
end AdS4CFT3.DiskQES.Angular
