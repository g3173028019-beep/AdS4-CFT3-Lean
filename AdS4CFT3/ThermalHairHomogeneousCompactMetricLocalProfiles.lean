import AdS4CFT3.ThermalHairHomogeneousCompactOriginalSolvedCoefficients
import AdS4CFT3.ThermalHairHomogeneousCompactLocalRadialWeights
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Local first-order profile algebra of the actual compact areal metric coefficients

The radius, inverse radius and compact Jacobian are
regular on each exterior compact interval. Their ordinary
parameter profiles are built from the true radius first
jet and the explicit local radial weights. The compact
blackening and original quartic force/potential consequently
have genuine Banach first-order profiles, using the genuine
compact mass and scalar readouts.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace CompactLocalRealReadout
variable {t u:ℝ}

theorem inverse_sqrt (U:u∈Ioo (0:ℝ) 1):
    CompactLocalRealReadout t u (fun _ x=>1/Real.sqrt x):=by
  apply radial U _
  intro x hx
  exact ((continuousAt_const : ContinuousAt (fun _ :ℝ=>(1:ℝ)) x).div
    Real.continuous_sqrt.continuousAt (Real.sqrt_pos.2 hx.1).ne').continuousWithinAt

theorem inverse_coordinate (U:u∈Ioo (0:ℝ) 1):
    CompactLocalRealReadout t u (fun _ x=>1/x):=by
  apply radial U _
  intro x hx
  exact ((continuousAt_const : ContinuousAt (fun _ :ℝ=>(1:ℝ)) x).div continuousAt_id hx.1.ne').continuousWithinAt

theorem actual_inverse_radius {R:ℝ→ℝ} (U:u∈Ioo (0:ℝ) 1)
    (D:DifferentiableAt ℝ R t) (Rp:0<R t):
    CompactLocalRealReadout t u (fun s x=>1/compactOriginalRadius R s x):=by
  have P:DifferentiableAt ℝ (fun s=>1/R s) t:=
    (hasDerivAt_const t (1:ℝ)).differentiableAt.div D Rp.ne'
  apply ((sqrt U).mul (parameter U P)).congr
  filter_upwards [D.continuousAt.eventually (Ioi_mem_nhds Rp)] with s Rs x X
  unfold compactOriginalRadius legacyCompactInverseAreal
  field_simp [Rs.ne', (Real.sqrt_pos.2 X.1).ne']

theorem actual_radius {R:ℝ→ℝ} (U:u∈Ioo (0:ℝ) 1) (D:DifferentiableAt ℝ R t):
    CompactLocalRealReadout t u (compactOriginalRadius R):=by
  apply ((parameter U D).mul (inverse_sqrt U)).congr
  exact Eventually.of_forall fun _ _ _=>by unfold compactOriginalRadius legacyCompactInverseAreal;ring

theorem actual_jacobian {R:ℝ→ℝ} (U:u∈Ioo (0:ℝ) 1)
    (D:DifferentiableAt ℝ R t) (Rp:0<R t):
    CompactLocalRealReadout t u (compactOriginalJacobian R):=by
  apply (((const U (-2)).mul (coordinate U)).mul (actual_inverse_radius U D Rp)).congr
  exact Eventually.of_forall fun _ _ _=>by unfold compactOriginalJacobian;ring

theorem actual_inverse_jacobian {R:ℝ→ℝ} (U:u∈Ioo (0:ℝ) 1) (D:DifferentiableAt ℝ R t):
    CompactLocalRealReadout t u (compactOriginalInverseJacobian R):=by
  apply (((const U (-1/2)).mul (actual_radius U D)).mul (inverse_coordinate U)).congr
  filter_upwards with s x X
  unfold compactOriginalInverseJacobian
  field_simp [X.1.ne'] <;> ring

theorem actual_blackening {R:ℝ→ℝ} {m:ℝ→ℝ→ℝ} (U:u∈Ioo (0:ℝ) 1)
    (D:DifferentiableAt ℝ R t) (Rp:0<R t) (M:CompactLocalRealReadout t u m):
    CompactLocalRealReadout t u (compactOriginalBlackening R m):=by
  apply ((((actual_radius U D).pow 2).sub (const U 1)).sub
    (((const U 2).mul M).mul (actual_inverse_radius U D Rp))).congr
  exact Eventually.of_forall fun _ _ _=>by unfold compactOriginalBlackening;ring

theorem quartic_potential (U:u∈Ioo (0:ℝ) 1) (h:ℝ) {φ:ℝ→ℝ→ℝ}
    (V:CompactLocalRealReadout t u φ):
    CompactLocalRealReadout t u (fun s x=>qBFPotential h (φ s x)):=by
  apply (((const U (-(9/8))).mul (V.pow 2)).add ((const U (h/4)).mul (V.pow 4))).congr
  exact Eventually.of_forall fun _ _ _=>by unfold qBFPotential;ring

theorem quartic_force (U:u∈Ioo (0:ℝ) 1) (h:ℝ) {φ:ℝ→ℝ→ℝ}
    (V:CompactLocalRealReadout t u φ):
    CompactLocalRealReadout t u (fun s x=>qBFQuarticForce h (φ s x)):=by
  apply (((const U (-(9/4))).mul V).add ((const U h).mul (V.pow 3))).congr
  exact Eventually.of_forall fun _ _ _=>by unfold qBFQuarticForce;ring

end CompactLocalRealReadout

#print axioms CompactLocalRealReadout.actual_blackening
#print axioms CompactLocalRealReadout.quartic_force
end AdS4CFT3.Scalar.Thermal.Homogeneous
