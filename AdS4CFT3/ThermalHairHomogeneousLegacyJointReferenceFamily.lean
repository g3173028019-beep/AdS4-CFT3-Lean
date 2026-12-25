import AdS4CFT3.ThermalHairHomogeneousLegacyMovingMatterSlabComponent
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingMetricSlabComponent
import AdS4CFT3.ThermalHairPolarActualCanonicalJointReference
import AdS4CFT3.ThermalHairPolarCanonicalSlabCutIdentity

/-! # Choose one actual relative reference horizon width for the original family

The true reference canonical slab theorem at (b,z₀)
selects a physical absolute endpoint. Its distance from
the original horizon becomes the common relative width
used by every nearby original family. Cutting each
individual true horizon chart to that same width keeps
literally the original physical coefficients; at the
reference the exact canonical restriction identity
retains both strict normal margins, true Schur unit and
original coupled contraction. No guessed common radius
or uniform background assumption beyond true horizons
is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Frequency
open scoped Topology

theorem actual_original_common_reference_family
    {R k d₀ p₀ p₁ l B₀ U₀:ℝ→ℝ} {b γ lam h A:ℝ} {m χ φ:QBFArealChart→ℝ} {z0:ℂ}
    (H:∀s,OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h s)
    (G:∀s,OriginalMetricSlab R k m χ A s)
    (lp:0<lam) (hz:0≤z0.re):
    ∃a:ℝ,0<a∧a≤A∧∃K:∀s,OriginalMetricSlab R k m χ a s,
      IsUnit (schur (canonicalSlab (H b) (K b)).toChart γ lam z0)∧
      ‖((K b).kg z0).variation‖<((K b).kg z0).index.re/2∧
      ‖((K b).longitudinal z0).variation‖<((K b).longitudinal z0).index.re/2∧
      ‖horizonOperator (canonicalSlab (H b) (K b)) (integralOp (K b).interval.le)
        (fun _=>perturbedMellin ((K b).kg z0) ((K b).indices_admissible hz).1)
        (fun _=>perturbedMellin ((K b).longitudinal z0) ((K b).indices_admissible hz).2) γ lam z0‖<1:=by
  obtain ⟨t,rt,tb,J⟩:=actual_canonical_joint_reference_slab (γ:=γ) (H b) (G b) lp hz
  generalize ha:t-R b=a at *
  have eq:t=R b+a:=by linarith
  subst t
  have ap:0<a:=by linarith
  have ab:a≤A:=by linarith
  let K:=fun s=>(G s).cut (show R s<R s+a by linarith) (show R s+a≤R s+A by linarith)
  have E:canonicalSlab (H b) (K b)=restrictChart tb (canonicalSlab (H b) (G b)):=canonicalSlab_cut_identity (H b) (G b) rt tb
  dsimp only at J
  refine ⟨a,ap,ab,K,?_,J.2.1,J.2.2.1,?_⟩
  · rw [E]
    exact nonvanishing_gives_unit _ J.1
  · rw [E]
    exact J.2.2.2

#print axioms actual_original_common_reference_family
end AdS4CFT3.Scalar.Thermal.Homogeneous
