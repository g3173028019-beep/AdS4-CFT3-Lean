import AdS4CFT3.DiskQESAngularRegularInverseScaledBound
import AdS4CFT3.DiskQESAngularWeakDualInverseIntegrable

/-! # Uniform dual gap derived from actual regular finite-energy inverse

If the optimum has merely AE positive gap and genuine L² inverse,
smooth periodic unweighted inverse representatives derive a bounded
dimensionless physical slope by their necessary axis trace. The
literal inverse normalization then implies a uniform positive gap.
This is not an inference from dual existence alone: it needs actual
inverse energy and regularity. The uniform-gap inverse coincides as
a Hilbert class with the original integrable inverse.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regular_integrable_inverse_uniform_gap {j : DiskEnergyHilbert}
    (I : PhysicalDualInverseIntegrable j) (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : Continuous R) (CA : ContDiff ℝ 1 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] A):
    ∃δ>0,∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x := by
  let u:=actualWeakDualIntegrableInverse j I
  obtain ⟨m,M,B⟩:=actual_regular_inverse_scaled_square_uniform_bound CR CA PR PA RR RA
  have N:exactWeakAreaForceVector u=j:=actual_weak_dual_integrable_inverse_normalizes j I G
  have Q:=actual_weak_area_force_gap_identity u
  rw [N] at Q
  refine ⟨(1+m)⁻¹,inv_pos.mpr (by linarith only [M]),?_⟩
  filter_upwards [B,Q] with x X Y
  have P:0<1+x.1^2*((u 0 x)^2+(u 1 x)^2):=by positivity
  rw [Y,inv_pow,sq_sqrt P.le]
  simpa only [one_div] using one_div_le_one_div_of_le P (by linarith only [X] : 1+x.1^2*((u 0 x)^2+(u 1 x)^2)≤1+m)

theorem actual_regular_uniform_gap_integrable_inverse_eq (j : DiskEnergyHilbert)
    (I : PhysicalDualInverseIntegrable j) {δ : ℝ} (D : 0<δ)
    (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x):
    actualWeakDualInverseGradient j D G=actualWeakDualIntegrableInverse j I := by
  obtain ⟨R,A⟩:=actual_weak_dual_inverse_representatives j D G
  obtain ⟨S,T⟩:=actual_weak_dual_integrable_inverse_reps j I
  apply PiLp.ext
  intro i
  fin_cases i
  · exact Lp.ext (R.trans S.symm)
  · exact Lp.ext (A.trans T.symm)

#print axioms actual_regular_integrable_inverse_uniform_gap
end AdS4CFT3.DiskQES.Angular
