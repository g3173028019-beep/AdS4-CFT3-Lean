import AdS4CFT3.ThermalHairHomogeneousLegacyJointNormalizedIncoming
import AdS4CFT3.ThermalHairHomogeneousLegacyJointReferenceFamily

/-! # Actual original near-bald two normalized incoming columns on one joint slab

The actual original chart continuity, physical canonical
reference short-slab choice, and exact original joint
SeedODE construction imply two literal advanced incoming
columns `(C,V)=(1,0),(0,1)` on the same moving distance
slab near each closed-causal reference frequency. No
jointly continuous incoming family or common contraction
is supplied as an assumption. The two solutions depend
jointly on the original background and frequency, with
all six original physical advanced fields continuous.
The independent phase and exterior matching steps are
needed to identify their complete physical UV traces.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Frequency
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

theorem actual_original_near_bald_joint_two_incoming_columns
    {R k d₀ p₀ p₁ l B₀ U₀ δ:ℝ→ℝ} {b γ h A lam:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (lp:0<lam) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ)
    (H:∀s,OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h s)
    (G:∀s,OriginalMetricSlab R k m χ A s)
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b)
    (z:X→ℂ) (Z:ContinuousAt z x0) (causal:∀x,0≤(z x).re):
    ∃a:ℝ,0<a∧a≤A∧∃K:∀s,OriginalMetricSlab R k m χ a s,
      ∃U V:∀x,Seed (R (s x)) (R (s x)+a),
        ContinuousAt (fun x=>movingSeedComponents (R (s x)) a (U x)) x0∧
        ContinuousAt (fun x=>movingSeedComponents (R (s x)) a (V x)) x0∧
        ∀ᶠ x in 𝓝 x0,
          SeedODE (K (s x)).interval (canonicalSlab (H (s x)) (K (s x)))
            (qBFMetricLapse χ (s x)) (legacyArealSpeed (qBFMetricLapse χ (s x)) (qBFMetricBlack m (s x)))
            (k (s x)) γ lam (z x) 1 0 (U x)∧
          SeedODE (K (s x)).interval (canonicalSlab (H (s x)) (K (s x)))
            (qBFMetricLapse χ (s x)) (legacyArealSpeed (qBFMetricLapse χ (s x)) (qBFMetricBlack m (s x)))
            (k (s x)) γ lam (z x) 0 1 (V x):=by
  obtain ⟨a,ap,aa,K,n,kg,sh,small⟩:=actual_original_common_reference_family (γ:=γ) (b:=b) H G lp (causal x0)
  rw [←sb] at n kg sh small
  obtain ⟨U,UC,UR⟩:=actual_original_near_bald_seed_on_reference ap gp Rc Rb D E Ends H K s sc sb z Z causal 1 0 kg sh n small
  obtain ⟨V,VC,VR⟩:=actual_original_near_bald_seed_on_reference ap gp Rc Rb D E Ends H K s sc sb z Z causal 0 1 kg sh n small
  exact ⟨a,ap,aa,K,U,V,UC,VC,UR.and VR⟩

#print axioms actual_original_near_bald_joint_two_incoming_columns
end AdS4CFT3.Scalar.Thermal.Homogeneous
