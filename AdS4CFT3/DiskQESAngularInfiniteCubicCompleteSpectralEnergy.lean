import AdS4CFT3.DiskQESAngularInfiniteCubicZeroModeParseval
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Complete physical spectral Jacobi energy of the actual infinite cubic QES
The actual completed periodic correction has a genuine
all-signed Fourier Parseval decomposition. Its zero term is
the actual regular radial mean graph's quadratic energy.
For every positive frequency the ± pair is the real
classical cosine/sine mode energy, with the exact 1/(2π)
normalization for our unnormalized measured moments.
Thus the total completed energy equals the true mean
graph energy plus the countable sum of actual finite
weighted strong-mode pair energies. The series is
genuinely summable: this is full measured mode completeness,
not a declaration of simultaneous pointwise convergence
of all classical interior derivatives.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalClassicalModePairEnergy (q : ℕ) (v w : ℝ→ℝ) : ℝ :=
  (1/(2*π))*(∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q v t+physicalClassicalModeDensity q w t)

structure PhysicalMeasuredClassicalMode (q : ℕ) (F : ℝ→ℝ) (z : ℝ×ℝ→ℝ)
    (u : DiskEnergyHilbert) (β : ℝ) (v : ℝ→ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 v (Ioo (0:ℝ) 1)
  equation : MixedModeResponse q F v
  measuredHeight : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z q β
  measuredSlope : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β
  radialEnergy : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume
  angularEnergy : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume

theorem actual_complete_gradient_unsigned_energy (u : DiskEnergyHilbert):
    (∫x,weakJacobiDensity u x ∂diskMeasure)=physicalSignedWeakModeEnergy u 0+
      2*(∑'q:ℕ+,physicalSignedWeakModeEnergy u (q:ℕ)) := by
  have E:=actual_complete_weak_gradient_parseval u
  rw [←E.tsum_eq]
  simpa only [two_nsmul,two_mul] using tsum_int_eq_zero_add_two_mul_tsum_pnat (physical_signed_weak_mode_energy_even u) E.summable

theorem actual_infinite_cubic_complete_spectral_energy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let V0:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P V0)
    ∃cs sn:ℕ+→ℝ→ℝ,
      (∀q:ℕ+,PhysicalMeasuredClassicalMode q.val (infiniteCubicModeSource n α j q.val 0) z u 0 (cs q)) ∧
      (∀q:ℕ+,PhysicalMeasuredClassicalMode q.val (infiniteCubicModeSource n α j q.val (0-π/2)) z u (0-π/2) (sn q)) ∧
      Summable (fun q:ℕ+=>physicalClassicalModePairEnergy q.val (cs q) (sn q)) ∧
      (∫x,weakJacobiDensity u x ∂diskMeasure)=graphQuadValue (actualCubicMeanGraph h)+
        ∑'q:ℕ+,physicalClassicalModePairEnergy q.val (cs q) (sn q) := by
  classical
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
  let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
  have V:∀β:ℝ,∀q:ℕ+,∃v:ℝ→ℝ,PhysicalMeasuredClassicalMode q.val
      (infiniteCubicModeSource n α j q.val β) z u β v:=by
    intro β q
    obtain ⟨v,VC,E,Vm,Vd,R,W,L⟩:=actual_infinite_cubic_mode_C2 H α O q.val β
    exact ⟨v,VC,E,Vm,Vd,R,W⟩
  choose cs HC using V 0
  choose sn HS using V (0-π/2)
  have M:∀q:ℕ+,physicalClassicalModePairEnergy q.val (cs q) (sn q)=
      2*physicalSignedWeakModeEnergy u (q.val:ℤ):=by
    intro q
    have E:=actual_classical_mode_pair_signed_energy H0 P U q.val
      (HC q).measuredHeight (HS q).measuredHeight (HC q).measuredSlope (HS q).measuredSlope
    rw [E]
    unfold physicalClassicalModePairEnergy
    ring
  have SI:Summable (fun q:ℕ+=>physicalSignedWeakModeEnergy u (q.val:ℤ)):=
    (actual_complete_weak_gradient_parseval u).summable.comp_injective
      (fun i j E=>Subtype.ext (Int.ofNat.inj E))
  have S:Summable (fun q:ℕ+=>physicalClassicalModePairEnergy q.val (cs q) (sn q)):=
    (SI.mul_left 2).congr (fun q=>(M q).symm)
  have E0:=actual_complete_gradient_unsigned_energy u
  change (∫x,weakJacobiDensity u x ∂diskMeasure)=physicalSignedWeakModeEnergy u 0+
    2*(∑'q:ℕ+,physicalSignedWeakModeEnergy u (q.val:ℤ)) at E0
  have Z0:physicalSignedWeakModeEnergy u 0=graphQuadValue (actualCubicMeanGraph h):=
    actual_infinite_cubic_zero_mode_parseval_energy H α O
  rw [Z0] at E0
  refine ⟨cs,sn,HC,HS,S,?_⟩
  change (∫x,weakJacobiDensity u x ∂diskMeasure)=graphQuadValue (actualCubicMeanGraph h)+
    ∑'q:ℕ+,physicalClassicalModePairEnergy q.val (cs q) (sn q)
  simp_rw [M,tsum_mul_left]
  exact E0

#print axioms actual_infinite_cubic_complete_spectral_energy
end AdS4CFT3.DiskQES.Angular
