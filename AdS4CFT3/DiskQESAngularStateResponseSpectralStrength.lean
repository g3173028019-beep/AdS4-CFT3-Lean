import AdS4CFT3.DiskQESAngularStateModeEnergySpectralSummable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quantitative full angular state-mode energy from the actual force norm
The preceding summable-energy statement can be sharpened to
an exact source-norm control. Positive and negative real
Fourier phase energies are equal, and the physical product
Parseval sum contains a separate nonnegative radial mean.
Consequently the sum of all positive q² response energies
is bounded by π/4 times the actual measured source norm
squared, with the true zero-source limit and normalization.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_positive_state_force_spectral_norm (F : DiskGradientL2):
    (∑'q:ℕ+,∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity F (q.val:ℤ) t)≤π*‖F‖^2 := by
  let J:=fun m:ℤ=>∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity F m t
  have E:=actual_physical_product_parseval (Lp.memLp F)
  have P:J.Even:=by
    intro m
    unfold J
    rw [physical_signed_density_neg]
  have A:=tsum_int_eq_zero_add_two_mul_tsum_pnat P E.summable
  have B:=E.tsum_eq
  change (∑'m:ℤ,J m)=2*π*(∫x,(F x)^2 ∂diskMeasure) at B
  rw [←disk_L2_norm_sq_integral,A] at B
  norm_num [nsmul_eq_mul] at B
  have N:0≤J 0:=by
    unfold J
    apply setIntegral_nonneg measurableSet_Ioo
    intro t T
    unfold physicalSignedMomentDensity
    positivity
  change (∑'q:ℕ+,J (q.val:ℤ))≤π*‖F‖^2
  nlinarith only [B,N]

theorem actual_state_response_positive_spectral_strength {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2)
    (v w : ℕ+→ℝ→ℝ)
    (V : ∀q:ℕ+,ClosedMeasuredStateMode q.val (weakPointwiseCosMoment F q.val 0)
      (weakPointwiseCosMoment (periodicHeightOperator H P (periodicHeightForce H P F)) q.val 0)
      (weakPointwiseCosMoment (weakUnweightedR (periodicHeightForce H P F).1) q.val 0) (v q))
    (W : ∀q:ℕ+,ClosedMeasuredStateMode q.val (weakPointwiseCosMoment F q.val (0-π/2))
      (weakPointwiseCosMoment (periodicHeightOperator H P (periodicHeightForce H P F)) q.val (0-π/2))
      (weakPointwiseCosMoment (weakUnweightedR (periodicHeightForce H P F).1) q.val (0-π/2)) (w q)):
    (∑'q:ℕ+,(q.val:ℝ)^2*(actualStateModeEnergy q.val (v q)+actualStateModeEnergy q.val (w q)))≤
      (π/4)*‖F‖^2 := by
  have S:=actual_state_mode_pair_energy_summable H P F v w V W
  have A:Summable (fun q:ℕ+=>∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity F (q.val:ℤ) t):=
    (actual_physical_product_parseval (Lp.memLp F)).summable.comp_injective (fun i j E=>Subtype.ext (Int.ofNat.inj E))
  have B:=S.tsum_le_tsum (g:=fun q:ℕ+=>(1/4)*(∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity F (q.val:ℤ) t)) (fun q=>by
    have C:=actual_cos_mode_L2 (Lp.memLp F) q.val 0
    have D:=actual_cos_mode_L2 (Lp.memLp F) q.val (0-π/2)
    rw [physical_signed_density_nat,actual_global_sin_moment_eq_cos,integral_add C D]
    have X:=(V q).sourceEnergyBound
    have Y:=(W q).sourceEnergyBound
    nlinarith only [X,Y]) (A.mul_left (1/4))
  rw [tsum_mul_left] at B
  have G:=actual_positive_state_force_spectral_norm F
  nlinarith only [B,G]

#print axioms actual_positive_state_force_spectral_norm
#print axioms actual_state_response_positive_spectral_strength
end AdS4CFT3.DiskQES.Angular
