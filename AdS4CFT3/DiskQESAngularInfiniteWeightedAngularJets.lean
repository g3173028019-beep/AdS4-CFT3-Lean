import AdS4CFT3.DiskQESAngularInfiniteWeightedGradient
import AdS4CFT3.DiskQESAngularInfinitePhysicalCubicCurrent

/-!
# Weighted angular derivatives of the genuine leading physical gradient
If in addition to the physical common-support source
bounds the amplitudes satisfy ∑ n_i M_i<∞, the actual
angular derivatives of both weighted leading gradient
components are uniformly bounded over the singular
physical chart. Rotate each true mode by π/2 and multiply
by n_i to get its actual mixed and angular second jets.
The existing full physical individual bounds then sum
with the actual stronger amplitude envelope, without
any unsupported assumption of uniform derivatives.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem real_mixed_mode_phase_shift (q : ℕ) (β : ℝ) (v : ℝ→ℝ) (t φ : ℝ):
    realModeRA q β v t φ=(q:ℝ)*realModeR q (β+π/2) v t φ := by
  unfold realModeRA realModeR
  rw [show (q:ℝ)*φ+(β+π/2)=(q:ℝ)*φ+β+π/2 by ring,cos_add_pi_div_two]
  ring

theorem real_angular_second_mode_phase_shift (q : ℕ) (β : ℝ) (v : ℝ→ℝ) (t φ : ℝ):
    realModeAA q β v t φ=(q:ℝ)*realModeA q (β+π/2) v t φ := by
  unfold realModeAA realModeA
  rw [show (q:ℝ)*φ+(β+π/2)=(q:ℝ)*φ+β+π/2 by ring,sin_add_pi_div_two]
  ring

theorem actual_infinite_weighted_angular_jet_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ)
    (S : Summable (fun i=>(n i:ℝ)*M i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    radialWeight t*(infiniteModeRA n α j t φ)^2≤ infinitePhysicalEnergySup a b c (fun i=>(n i:ℝ)*M i) ∧
      angularWeight t*(infiniteModeAA n α j t φ)^2≤ infinitePhysicalEnergySup a b c (fun i=>(n i:ℝ)*M i) := by
  let E:=uniformPhysicalModeEnvelope a b c
  have E0:=uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  let m:=fun i=>(n i:ℝ)*M i
  have m0:∀i,0≤m i:=fun i=>mul_nonneg (Nat.cast_nonneg _) (H.smooth.amplitude_nonneg i)
  let v:=fun i=>positiveLeadingResponse (n i) (j i)
  have R:∀i,radialWeight t*(realModeRA (n i) (α i) (v i) t φ)^2≤(m i)^2*E:=by
    intro i
    have B:radialWeight t*(realModeR (n i) (α i+π/2) (v i) t φ)^2≤(M i)^2*E:=
      (actual_mode_weighted_gradient_components H (fun k=>α k+π/2) i T φ).1
    rw [real_mixed_mode_phase_shift]
    calc
      _=(n i:ℝ)^2*(radialWeight t*(realModeR (n i) (α i+π/2) (v i) t φ)^2):=by ring
      _≤(n i:ℝ)^2*((M i)^2*E):=mul_le_mul_of_nonneg_left B (sq_nonneg _)
      _=_:=by unfold m;ring
  have A:∀i,angularWeight t*(realModeAA (n i) (α i) (v i) t φ)^2≤(m i)^2*E:=by
    intro i
    have B:angularWeight t*(realModeA (n i) (α i+π/2) (v i) t φ)^2≤(M i)^2*E:=
      (actual_mode_weighted_gradient_components H (fun k=>α k+π/2) i T φ).2
    rw [real_angular_second_mode_phase_shift]
    calc
      _=(n i:ℝ)^2*(angularWeight t*(realModeA (n i) (α i+π/2) (v i) t φ)^2):=by ring
      _≤(n i:ℝ)^2*((M i)^2*E):=mul_le_mul_of_nonneg_left B (sq_nonneg _)
      _=_:=by unfold m;ring
  exact ⟨weighted_component_tsum_bound P E0 m0 S R,weighted_component_tsum_bound W E0 m0 S A⟩

#print axioms actual_infinite_weighted_angular_jet_bound
end AdS4CFT3.DiskQES.Angular
