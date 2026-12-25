import AdS4CFT3.DiskQESAngularStateFourierMeasuredIdentification
import AdS4CFT3.DiskQESAngularDirectWeakPhysicalCutoff

/-!
# Actual direct physical-z cutoff for an arbitrary supplied L² state response
The genuine periodic Hilbert adjoint of the actual state
height force admits a true measured full continuous Fourier
height, with actual uniform t^(3/2) conformal-rim trace.
The new angular smoothing is derived from plain actual L²
state force energy, not extra source derivatives. This
height is the canonical measured weak height and its
direct physical-z cutoff has the exact finite part.
The derivatives remain genuine measured weak components;
the theorem is not a claim of classical smoothness of an
arbitrary quantum state's entropy functional.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_force_direct_physical_cutoff {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2):
    let u:=periodicHeightForce H P F
    let z:=periodicHeightOperator H P u
    ∃h:ℝ×ℝ→ℝ,Measurable h ∧ h=ᵐ[diskMeasure] z ∧
      (∃D≥0,∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤D*t*sqrt t) ∧
      Tendsto (fun p:ℝ=>fullPhysicalArea p h (weakUnweightedR u.1) (weakUnweightedA u.1)-2*π/p)
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π+weakPhysicalAreaDefect u.1)) := by
  classical
  dsimp only
  let u:=periodicHeightForce H P F
  let z:=periodicHeightOperator H P u
  have L:∀β:ℝ,∀q:ℕ+,∃v:ℝ→ℝ,ClosedMeasuredStateMode q.val (weakPointwiseCosMoment F q.val β)
      (weakPointwiseCosMoment z q.val β) (weakPointwiseCosMoment (weakUnweightedR u.1) q.val β) v:=
    fun β q=>actual_state_positive_mode_complete H P F q.val q.pos β
  choose v V using L 0
  choose w W using L (0-π/2)
  obtain ⟨m,MC,MM,C,C0,B⟩:=actual_state_zero_mode_closed_height H P F
  have S:=actual_state_mode_pair_sqrt_summable H P F v w V W
  have S0:Summable (fun q:ℕ+=>statePairEnvelope q.val (v q) (w q)):=S.div_const π
  obtain ⟨MH,U,D,D0,TB⟩:=actual_state_uniform_fourier_trace V W S0 MC C0 B
  let h:=actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w
  have E:h=ᵐ[diskMeasure] z:=
    actual_state_uniform_height_identified U MH D0 TB MM (fun q=>(V q).measured) (fun q=>(W q).measured)
  exact ⟨h,MH,E,⟨D,D0,TB⟩,direct_weak_measured_physical_finite_part MH u.1 D0 TB⟩

#print axioms actual_state_force_direct_physical_cutoff
end AdS4CFT3.DiskQES.Angular
