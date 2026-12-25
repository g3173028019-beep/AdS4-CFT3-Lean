import AdS4CFT3.ThermalHairHomogeneousLegacyMovingMatterSlabContinuity
import AdS4CFT3.ThermalHairPolarMovingNormalizedSeedConstruction
import AdS4CFT3.ThermalHairPolarJointMovingChartParameterLift

/-! # Genuine original near-bald normalized incoming family on a reference slab

The joint chart continuity premises of the actual moving
normalized SeedODE construction are derived from the
literal original weighted quartic family and individual
true horizon limits. The parameter may include a complex
causal frequency together with the real background
parameter. We obtain exactly the physical two normalized
advanced incoming columns on one reference slab, all six
fields jointly continuous, rather than assuming a joint
normalized family. Choosing the reference slab itself is
handled by the separate physical canonical reference
existence theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Frequency
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

theorem actual_original_near_bald_seed_on_reference
    {R k d₀ p₀ p₁ l B₀ U₀ δ:ℝ→ℝ} {b γ h a lam:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (ap:0<a) (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ)
    (H:∀s,OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h s)
    (G:∀s,OriginalMetricSlab R k m χ a s)
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b)
    (z:X→ℂ) (Z:ContinuousAt z x0) (causal:∀x,0≤(z x).re)
    (C V:ℂ)
    (kg:‖((G (s x0)).kg (z x0)).variation‖<((G (s x0)).kg (z x0)).index.re/2)
    (sh:‖((G (s x0)).longitudinal (z x0)).variation‖<((G (s x0)).longitudinal (z x0)).index.re/2)
    (n:IsUnit (schur (canonicalSlab (H (s x0)) (G (s x0))).toChart γ lam (z x0)))
    (small:‖horizonOperator (canonicalSlab (H (s x0)) (G (s x0))) (integralOp (G (s x0)).interval.le)
      (fun _=>perturbedMellin ((G (s x0)).kg (z x0)) ((G (s x0)).indices_admissible (causal x0)).1)
      (fun _=>perturbedMellin ((G (s x0)).longitudinal (z x0)) ((G (s x0)).indices_admissible (causal x0)).2) γ lam (z x0)‖<1):
    ∃seed:∀x,Seed (R (s x)) (R (s x)+a),
      ContinuousAt (fun x=>movingSeedComponents (R (s x)) a (seed x)) x0∧
      ∀ᶠ x in 𝓝 x0,SeedODE (G (s x)).interval (canonicalSlab (H (s x)) (G (s x)))
        (qBFMetricLapse χ (s x)) (legacyArealSpeed (qBFMetricLapse χ (s x)) (qBFMetricBlack m (s x)))
        (k (s x)) γ lam (z x) C V (seed x) :=by
  have P0:=actual_original_moving_metric_slab_continuity ap gp Rc Rb D E Ends G (fun s=>(H s).speed)
  have B0:=actual_original_moving_canonical_chart_continuity ap gp Rc Rb D E Ends H G
  rw [←sb] at P0 B0
  let R':=fun x=>R (s x)
  let k':=fun x=>k (s x)
  let d':=fun x=>qBFMetricLapse χ (s x)
  let speed':=fun x=>legacyArealSpeed (qBFMetricLapse χ (s x)) (qBFMetricBlack m (s x))
  let G':=fun x=>G (s x)
  let H':=fun x=>canonicalSlab (H (s x)) (G (s x))
  have P:MovingMetricPathContinuity R' k' d' speed' G' x0:=P0.parameter_comp sc
  have B:JointMatterChartContinuity (fun x=>rebaseMatterChart (R' x) a (H' x)) x0:=B0.parameter_comp sc
  obtain ⟨seed,S0,rows⟩:=actual_moving_normalized_seed_from_reference R' k' d' speed' G' P ap H' B
    (fun _=>γ) (fun _=>lam) z continuousAt_const continuousAt_const Z causal kg sh n C V small
  exact ⟨seed,S0,rows.mono fun _ h=>h.1⟩

#print axioms actual_original_near_bald_seed_on_reference
end AdS4CFT3.Scalar.Thermal.Homogeneous
