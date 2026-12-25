import AdS4CFT3.MellinOddKKSixthJoinedPrefix6
import AdS4CFT3.MellinOddKKSixthPhysicalWindows
import AdS4CFT3.MellinOddKKSixthRawLimit
import AdS4CFT3.MellinMixedKKSixthShrinkingBin
/-!
# The source-resolved six-shell match, with all seven charge bins restored

The boundary consists only of the previous fifth triangle, its two
old spin-sixth endpoints and the two archived finite source traces.
None of the five newly completed sixth-shell primary rays are assumed.
The bulk optical limit is independently computed in its own variables.
The CFT correction has positive sign and a calculable leading size
before the continuum limit. This is one normal derivative and is not
a proof of the full angular distribution.
-/
namespace AdS4CFT3.MellinOddKKSixthFreshRawMatch
open Filter
open scoped Topology
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthFiniteSource (Archive)
open MellinOddKKSixthSevenRawBins (measured calibrated)
open MellinOddKKSixthChargeUnits (Raw observed)
open MellinOddKKSixthRawLimit (optical)
noncomputable section

def Earlier:Prop:=∀b:ℕ,Archive (oddCharge b)
theorem binwise (earlier:Earlier) (b:ℕ):measured b=calibrated b:=by
  have reg:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  exact MellinOddKKSixthSevenRawBins.at_charge b
    (MellinOddKKSixthJoinedPrefix6.rows reg (earlier b) (i:=6) (j:=0) (by decide) (by decide))
    (fun k j h=>(earlier k).lower j 0 (by omega))
theorem independent (earlier:Earlier):
    Tendsto (fun b=>(measured b:ℝ)) atTop (𝓝 (125520/1001)) ∧
    Tendsto optical (𝓝[<] 1) (𝓝 (125520/1001)):=by
  constructor
  · simpa only [binwise earlier] using MellinOddKKSixthRawLimit.limits.1
  · exact MellinOddKKSixthRawLimit.bulk
theorem finite_and_rate (earlier:Earlier):
    (∀b,125520/1001<(measured b:ℝ)) ∧
    Tendsto (fun b:ℕ=>((b:ℝ)+6)*((measured b:ℝ)-125520/1001)) atTop (𝓝 (2171280/1001)):=by
  constructor
  · intro b;rw [binwise earlier];exact MellinOddKKSixthRawLimit.finite_above b
  · simpa only [binwise earlier] using MellinOddKKSixthRawLimit.limits.2
theorem physical (earlier:Earlier) (A:ℕ→ℝ) (nz:∀k,A k≠0) (Y:ℕ→ℕ→ℕ→ℝ)
    (ward:∀k,Raw (oddCharge k) (A k) (Y k)):
    Tendsto (observed A Y) atTop (𝓝 (125520/1001)) ∧
    Tendsto optical (𝓝[<] 1) (𝓝 (125520/1001)):=by
  have local_eq (b:ℕ):observed A Y b=(measured b:ℝ):=MellinOddKKSixthChargeUnits.exact A nz Y ward b
  exact ⟨(independent earlier).1.congr' (.of_forall fun b=>(local_eq b).symm),(independent earlier).2⟩
/-- One sixth-shell readout only assumes the 84 genuine raw Ward
moments in its seven triangular windows. Other external charge
amplitudes and higher angular source moments may be arbitrary. -/
theorem finite_window (earlier:Earlier) (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (b:ℕ)
    (nz:MellinOddKKSixthPhysicalWindows.Nonzero A b) (data:MellinOddKKSixthPhysicalWindows.Inputs A Y b):
    observed A Y b=(MellinOddKKSixthRawLimit.closed ((b:ℚ)+6):ℝ) ∧
    125520/1001<observed A Y b:=by
  rw [MellinOddKKSixthPhysicalWindows.calibrated A Y b nz data,binwise earlier b]
  exact ⟨by rw [MellinOddKKSixthRawLimit.raw_formula],MellinOddKKSixthRawLimit.finite_above b⟩
/-- Same physical result in the original KK density rather than the
normalized edge ratio. The boundary finite difference carries a
factor of 6!, while the square-root phase space contributes √2. -/
theorem physical_density (earlier:Earlier) (A:ℕ→ℝ) (nz:∀k,A k≠0) (Y:ℕ→ℕ→ℕ→ℝ)
    (ward:∀k,Raw (oddCharge k) (A k) (Y k)):
    Tendsto (fun b=>MellinMixedKKPhysicalChargeDensity.K*Real.sqrt 2/720*observed A Y b)
      atTop (𝓝 (16736*Real.sqrt 2/(2145*Real.pi))) ∧
    Tendsto (MellinMixedKKThresholdPhaseJet.residual 6) (𝓝[<] 1)
      (𝓝 (16736*Real.sqrt 2/(2145*Real.pi))):=by
  refine ⟨?_,MellinMixedKKThresholdPhaseJet.sixth_jet⟩
  have L:=((physical earlier A nz Y ward).1).const_mul (MellinMixedKKPhysicalChargeDensity.K*Real.sqrt 2/720)
  convert! L using 2
  unfold MellinMixedKKPhysicalChargeDensity.K;field_simp [Real.pi_pos.ne'] <;> ring
/-- Physical bin with vanishing width h: its first six lower Taylor
terms removed in the original contact phase space. This compares an
integrated detector observable, not a freely chosen angular measure. -/
theorem end_bin (earlier:Earlier) (A:ℕ→ℝ) (nz:∀k,A k≠0) (Y:ℕ→ℕ→ℕ→ℝ)
    (ward:∀k,Raw (oddCharge k) (A k) (Y k)):
    Tendsto (fun b=>MellinMixedKKPhysicalChargeDensity.K*Real.sqrt 2/5400*observed A Y b)
      atTop (𝓝 (33472*Real.sqrt 2/(32175*Real.pi))) ∧
    Tendsto (fun x=>MellinMixedKKSixthShrinkingBin.bin x/MellinMixedKKSixthShrinkingBin.width x)
      (𝓝[<] 1) (𝓝 (33472*Real.sqrt 2/(32175*Real.pi))):=by
  refine ⟨?_,MellinMixedKKSixthShrinkingBin.mass_limit⟩
  have L:=((physical earlier A nz Y ward).1).const_mul (MellinMixedKKPhysicalChargeDensity.K*Real.sqrt 2/5400)
  convert! L using 2
  unfold MellinMixedKKPhysicalChargeDensity.K;field_simp [Real.pi_pos.ne'] <;> ring
#print axioms end_bin
#print axioms physical_density
#print axioms independent
#print axioms physical
end
end AdS4CFT3.MellinOddKKSixthFreshRawMatch
