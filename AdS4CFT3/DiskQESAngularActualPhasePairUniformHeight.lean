import AdS4CFT3.DiskQESAngularActualModeSqrtEnergySummable
import AdS4CFT3.DiskQESAngularActualFinitePhaseReconstruction

/-!
# Actual normalized real phase pairs: uniform and sharp rim bounds
The canonical finite Fourier reconstruction uses 1/π
normalized real pairs. Their genuine pointwise heights are
bounded by the sum of their actual square-root modal energies
divided by π; the sharp radial Hardy estimate adds a uniform
factor (2/3)t sqrt(t) in the physical rim strip. The
previous source angular energy theorem makes these actual
envelopes summable and hence allows uniform height control
without claiming a uniform derivative series.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualPhasePairHeightEnvelope (q : ℕ) (v w : ℝ→ℝ) :=
  (sqrt (actualModeEnergy q v)+sqrt (actualModeEnergy q w))/π

theorem actual_phase_pair_height_envelope_nonneg (q : ℕ) (v w : ℝ→ℝ):
    0≤actualPhasePairHeightEnvelope q v w:=by unfold actualPhasePairHeightEnvelope;positivity

theorem actual_phase_pair_uniform_height {q : ℕ} (Q : 0<q) {F J v w : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (K : MixedPhysicalModeResponse q J w)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    |physicalPhasePairGraph q v w t φ|≤actualPhasePairHeightEnvelope q v w := by
  obtain ⟨V0,V1,VL⟩:=actual_physical_positive_mode_endpoint_trace Q G
  obtain ⟨W0,W1,WL⟩:=actual_physical_positive_mode_endpoint_trace Q K
  have A:=actual_closed_mode_uniform_height Q G V0 V1 VL T
  have B:=actual_closed_mode_uniform_height Q K W0 W1 WL T
  unfold physicalPhasePairGraph scalePhysicalGraph sumPhysicalGraph singlePhaseModeGraph actualPhasePairHeightEnvelope
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/π)]
  have X:=abs_add_le (v t*cos ((q:ℝ)*φ+0)) (w t*cos ((q:ℝ)*φ+(0-π/2)))
  have Y:|v t*cos ((q:ℝ)*φ+0)|≤sqrt (actualModeEnergy q v):=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa only [mul_one] using A)
  have Z:|w t*cos ((q:ℝ)*φ+(0-π/2))|≤sqrt (actualModeEnergy q w):=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa only [mul_one] using B)
  exact (mul_le_mul_of_nonneg_left (X.trans (add_le_add Y Z)) (by positivity)).trans_eq (by ring)

theorem actual_phase_pair_rim_height {q : ℕ} (Q : 0<q) {F J v w : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (K : MixedPhysicalModeResponse q J w)
    {t : ℝ} (T : 0≤t) (T1 : t≤1/2) (φ : ℝ):
    |physicalPhasePairGraph q v w t φ|≤(2/3)*actualPhasePairHeightEnvelope q v w*t*sqrt t := by
  obtain ⟨V0,V1,VL⟩:=actual_physical_positive_mode_endpoint_trace Q G
  obtain ⟨W0,W1,WL⟩:=actual_physical_positive_mode_endpoint_trace Q K
  have A:=actual_closed_mode_rim_height G V0 VL T T1
  have B:=actual_closed_mode_rim_height K W0 WL T T1
  unfold physicalPhasePairGraph scalePhysicalGraph sumPhysicalGraph singlePhaseModeGraph actualPhasePairHeightEnvelope
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/π)]
  have X:=abs_add_le (v t*cos ((q:ℝ)*φ+0)) (w t*cos ((q:ℝ)*φ+(0-π/2)))
  have Y:|v t*cos ((q:ℝ)*φ+0)|≤(2/3)*sqrt (actualModeEnergy q v)*t*sqrt t:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa only [mul_one] using A)
  have Z:|w t*cos ((q:ℝ)*φ+(0-π/2))|≤(2/3)*sqrt (actualModeEnergy q w)*t*sqrt t:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa only [mul_one] using B)
  exact (mul_le_mul_of_nonneg_left (X.trans (add_le_add Y Z)) (by positivity)).trans_eq (by ring)

theorem actual_phase_pair_envelope_summable {F J : ℕ+→ℝ→ℝ} (v w : ℕ+→ℝ→ℝ)
    (G : ∀q:ℕ+,MixedPhysicalModeResponse q.val (F q) (v q))
    (K : ∀q:ℕ+,MixedPhysicalModeResponse q.val (J q) (w q))
    (S : Summable (fun q:ℕ+=>(q.val:ℝ)^2*(actualModeEnergy q.val (v q)+actualModeEnergy q.val (w q)))):
    Summable (fun q:ℕ+=>actualPhasePairHeightEnvelope q.val (v q) (w q)) := by
  have B:=positive_frequency_pair_sqrt_energy_summable
    (fun q:ℕ+=>actualModeEnergy q.val (v q)) (fun q:ℕ+=>actualModeEnergy q.val (w q))
    (fun q=>actual_mode_energy_nonneg (G q)) (fun q=>actual_mode_energy_nonneg (K q)) S
  exact B.div_const π

#print axioms actual_phase_pair_envelope_summable
#print axioms actual_phase_pair_rim_height
end AdS4CFT3.DiskQES.Angular
