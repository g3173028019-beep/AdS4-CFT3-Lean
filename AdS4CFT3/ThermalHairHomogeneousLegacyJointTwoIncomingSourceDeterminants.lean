import AdS4CFT3.ThermalHairHomogeneousLegacyJointTwoIncomingColumns
import AdS4CFT3.ThermalHairHomogeneousLegacyJointNormalizedSeedSources

/-! # The actual original near-bald two normalized incoming source columns are jointly continuous

Starting from the original weighted quartic real
on-shell family and true individual nonextremal regular
horizon geometry, construct both standard advanced
normalized incoming columns on one actual moving slab.
At a common interior moving distance, use the literal
physical stationary normalization with the original
boundary-zero optical primitive. Propagate those
actual columns by the exact original real polynomial
radial equations to compute their physical metric, BF
Dirichlet and mixed source determinant.

The ground-state reference background need not supply
a joint incoming selection, a common contraction or
joint Cauchy data. The only ordinary exterior input is
the actual real regular exterior chart with its exact
geometric rows, individually for the underlying
physical backgrounds. The result includes the static
frequency as a statement about the continuous
polynomialized source columns; no off-shell extension
is identified as a static original solution here.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Frequency Polar.Flux Polar.Flux.Window
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

set_option maxHeartbeats 500000 in
theorem actual_original_near_bald_joint_incoming_source_determinants
    {R k d₀ p₀ p₁ l B₀ U₀ δ:ℝ→ℝ} {b γ h A lam μ:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (lp:0<lam) (mp:0<μ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ u in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom u (δ u))
    (Ends:∀ᶠ u in 𝓝 b,OriginalIndividualTipFluxEnd (R u) γ h u m χ φ)
    (H:∀u,OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h u)
    (G:∀u,OriginalMetricSlab R k m χ A u)
    (pos:∀u,∀r>R u,0<legacyArealSpeed (qBFMetricLapse χ u) (qBFMetricBlack m u) r)
    (cont:∀u,∀r>R u,ContinuousAt (legacyArealSpeed (qBFMetricLapse χ u) (qBFMetricBlack m u)) r)
    (τ:ℝ→ℝ→ℝ)
    (τd:∀ᶠ u in 𝓝 b,∀r>R u,HasDerivAt (τ u) (1/legacyArealSpeed (qBFMetricLapse χ u) (qBFMetricBlack m u) r) r)
    (τUV:∀ᶠ u in 𝓝 b,Tendsto (τ u) atTop (𝓝 0))
    (F:∀e:ℝ,0<e→∀u,OriginalMovingRealExterior R γ lam μ h e m χ φ u)
    (K:∀u,OriginalQuarticRealExterior R γ lam μ h 3 m χ φ u)
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b)
    (z:X→ℂ) (Z:ContinuousAt z x0) (causal:∀x,0≤(z x).re) (κ:ℝ):
    ∃a:ℝ,0<a∧a≤A∧∃e:ℝ,∃ep:0<e,∃ea:e<a,e≤1/2∧
      ∃J:∀u,OriginalMetricSlab R k m χ a u,
      ∃U V:∀x,Seed (R (s x)) (R (s x)+a),
        ContinuousAt (fun x=>movingSeedComponents (R (s x)) a (U x)) x0∧
        ContinuousAt (fun x=>movingSeedComponents (R (s x)) a (V x)) x0∧
        (∀ᶠ x in 𝓝 x0,
          SeedODE (J (s x)).interval (canonicalSlab (H (s x)) (J (s x)))
            (qBFMetricLapse χ (s x)) (legacyArealSpeed (qBFMetricLapse χ (s x)) (qBFMetricBlack m (s x)))
            (k (s x)) γ lam (z x) 1 0 (U x)∧
          SeedODE (J (s x)).interval (canonicalSlab (H (s x)) (J (s x)))
            (qBFMetricLapse χ (s x)) (legacyArealSpeed (qBFMetricLapse χ (s x)) (qBFMetricBlack m (s x)))
            (k (s x)) γ lam (z x) 0 1 (V x))∧
        let u:=originalMovingStationaryInput R m χ τ s z U ep ea
        let v:=originalMovingStationaryInput R m χ τ s z V ep ea
        let Su:=originalMovingSourceColumn (F e ep) s z u
        let Sv:=originalMovingSourceColumn (F e ep) s z v
        ContinuousAt (Su.dirichletDeterminant Sv) x0∧
        ContinuousAt (Su.robinDeterminant Sv (fun _=>κ) (fun _=>μ)) x0:=by
  obtain ⟨a,ap,aa,J,U,V,UC,VC,rows⟩:=actual_original_near_bald_joint_two_incoming_columns gp lp Rc Rb D E Ends H G s sc sb z Z causal
  let e:=min (a/2) (1/2)
  have ep:0<e:=lt_min (by linarith) (by norm_num)
  have es:e≤1/2:=min_le_right _ _
  have ea:e<a:=(min_le_left (a/2) (1/2)).trans_lt (by linarith)
  have C:=actual_original_joint_normalized_seed_sources gp hp Rc Rb D E pos cont τ τd τUV s sc sb z Z U V UC VC ep ea es (F e ep) K κ mp
  exact ⟨a,ap,aa,e,ep,ea,es,J,U,V,UC,VC,rows,C⟩

#print axioms actual_original_near_bald_joint_incoming_source_determinants
end AdS4CFT3.Scalar.Thermal.Homogeneous
