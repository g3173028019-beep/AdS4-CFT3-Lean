import AdS4CFT3.DiskQESAngularUniformAxisEnergy
import AdS4CFT3.DiskQESAngularUniformRimEnergy
import AdS4CFT3.DiskQESAngularUniformInteriorEnergy

/-!
# Full physical uniform mode energy from common support gaps

The separately proved actual endpoint and compact-subchart
estimates cover the complete physical interval. If the
incoming smoothly supported Fourier sources share both
physical support gaps, the actual radial quadratic energy
density of each response is bounded by C² times a single
frequency-independent constant. This controls the physically
weighted derivative sums needed for true quartic entropy.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk

def uniformRimEnergyEnvelope (a b : ℝ) := (rimModeSlopeEnvelope a b)^2+1/(a^2*(1-b^2))
def uniformAxisEnergyEnvelope (a c : ℝ) :=4*(1+1/c^2)/(a^2*(1-c^2))
def uniformPhysicalModeEnvelope (a b c : ℝ) :=
  uniformRimEnergyEnvelope a b+interiorModeEnergyEnvelope a b c ((c+1)/2)+uniformAxisEnergyEnvelope a c

theorem uniform_rim_energy_envelope_nonneg {a b : ℝ} (A : 0<a) (B : 0<b) (B1 : b<1):
    0≤uniformRimEnergyEnvelope a b := by
  have G:=Renyi.Disk.gap B.le B1
  unfold uniformRimEnergyEnvelope;positivity

theorem uniform_axis_energy_envelope_nonneg {a c : ℝ} (A : 0<a) (C : 0<c) (C1 : c<1):
    0≤uniformAxisEnergyEnvelope a c := by
  have G:=Renyi.Disk.gap C.le C1
  unfold uniformAxisEnergyEnvelope;positivity

theorem uniform_physical_energy_envelope_nonneg {a b c : ℝ} (A : 0<a) (B : 0<b) (BC : b≤c) (C1 : c<1):
    0≤uniformPhysicalModeEnvelope a b c := by
  have R:=uniform_rim_energy_envelope_nonneg A B (BC.trans_lt C1)
  have I:=interior_mode_energy_envelope_nonneg A B BC (show c<(c+1)/2 by linarith only [C1])
    (show (c+1)/2<1 by linarith only [C1])
  have G:=uniform_axis_energy_envelope_nonneg A (B.trans_le BC) C1
  unfold uniformPhysicalModeEnvelope;positivity

theorem actual_mode_complete_uniform_physical_energy {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {a b c C : ℝ} (A : 0<a) (B : 0<b) (BC : b≤c) (C1 : c<1) (BA : b<a) (C0 : 0≤C)
    (U : ∀t∈Icc (0:ℝ) 1,|j t|≤C) (Zr : ∀t∈Ioo (0:ℝ) a,j t=0)
    (Za : ∀t∈Icc c 1,j t=0) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    modeWeakPair n (positiveLeadingResponse n j) (positiveLeadingResponse n j) t≤C^2*uniformPhysicalModeEnvelope a b c := by
  have R:=uniform_rim_energy_envelope_nonneg A B (BC.trans_lt C1)
  have D:c<(c+1)/2:=by linarith only [C1]
  have D1:(c+1)/2<1:=by linarith only [C1]
  have I:=interior_mode_energy_envelope_nonneg A B BC D D1
  have G:=uniform_axis_energy_envelope_nonneg A (B.trans_le BC) C1
  by_cases X:t≤b
  · have E:=actual_mode_rim_uniform_energy N J A B (BC.trans_lt C1) BA C0 U Zr ⟨T.1,X⟩
    change _≤C^2*uniformRimEnergyEnvelope a b at E
    exact E.trans (mul_le_mul_of_nonneg_left (by unfold uniformPhysicalModeEnvelope;linarith only [I,G]) (sq_nonneg _))
  · by_cases Y:t≤c
    · have E:=actual_mode_interior_uniform_energy N J A B BC D D1 C0 U Zr ⟨(lt_of_not_ge X).le,Y⟩
      exact E.trans (mul_le_mul_of_nonneg_left (by unfold uniformPhysicalModeEnvelope;linarith only [R,G]) (sq_nonneg _))
    · have E:=actual_positive_axis_uniform_energy N J A (B.trans_le BC) C1 C0 U Zr Za ⟨(lt_of_not_ge Y).le,T.2⟩
      change _≤C^2*uniformAxisEnergyEnvelope a c at E
      exact E.trans (mul_le_mul_of_nonneg_left (by unfold uniformPhysicalModeEnvelope;linarith only [R,I]) (sq_nonneg _))

#print axioms actual_mode_complete_uniform_physical_energy
end AdS4CFT3.DiskQES.Angular
