import AdS4CFT3.HydroElectricRNFiniteKThroatOpticalLimit
import AdS4CFT3.HydroElectricRNFiniteKThroatPhysicalLimit
/-!
# Actual canonically normalized inner Schwarzschild wave limit

The hot horizon-normalized EF amplitude is now multiplied by
the true RN optical factor, whose absolute depth was integrated
from the AdS₄ boundary. The full incoming Schwarzschild wave
converges to the physical hypergeometric AdS₂ field at any fixed
positive throat radius, with no arbitrary multiplicative phase.
The boundary-normalized RN response, which requires the
overlap with the outer solution, is a distinct limit.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
open ThroatHypergeom

def hotEF (κ K:ℝ) (c:ℝ→ℝ) (s:ℂ) (R ε:ℝ) (H:0<κ) (S:0≤s.re):ℂ:=
  if E:0<ε then if A:ε*κ≤3 then scaledY ε κ K (c ε) s E H A S R else 0 else 0
def hotCanonical (κ K:ℝ) (c:ℝ→ℝ) (s:ℂ) (R ε:ℝ) (H:0<κ) (S:0≤s.re):ℂ:=
  Complex.exp (-s*(scaledDepth ε κ R:ℂ))*hotEF κ K c s R ε H S

lemma actual_hotEF {κ K R ε:ℝ} (c:ℝ→ℝ) (s:ℂ) (H:0<κ) (S:0≤s.re)
    (E:0<ε) (A:ε*κ≤3):
    hotEF κ K c s R ε H S=scaledY ε κ K (c ε) s E H A S R:=by simp [hotEF,E,A]

lemma optical_exact {κ R ε:ℝ} (s:ℂ):
    Complex.exp (-s*(scaledDepth ε κ R:ℂ))=phase (nearCharge ε κ) ((ε:ℂ)*s) (nearRadius ε R):=by
  unfold scaledDepth phase
  push_cast
  congr 1;ring

lemma ref_canonical {κ R:ℝ} (H:0<κ) (d:ℝ) (s:ℂ):
    Complex.exp (-s*(refDepth κ R:ℂ))*refY κ d s R=radialWave κ d s R:=by
  unfold refDepth refY localEF pref radialWave localWave amp μT
  rw [←mul_assoc,←Complex.exp_add]
  push_cast
  congr 2
  ring

lemma eventually_physical {κ:ℝ} (H:0<κ):
    ∀ᶠε:ℝ in 𝓝[>](0:ℝ),0<ε ∧ ε*κ≤3:=by
  have h:0<3/κ:=by positivity
  have N:Iio (3/κ)∈𝓝[>](0:ℝ):=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)
  filter_upwards [self_mem_nhdsWithin,N] with ε (E:0<ε) (B:ε<3/κ)
  exact ⟨E,(lt_div_iff₀ H).mp B |>.le⟩

lemma hotEF_tendsto {κ K d R:ℝ} {s:ℂ} {c:ℝ→ℝ}
    (H:0<κ) (S:0≤s.re) (R0:0<R) (CC:Continuous c)
    (mass:V 3 K (c 0) 1=6*localMass d):
    Tendsto (fun ε=>hotEF κ K c s R ε H S) (𝓝[>](0:ℝ)) (𝓝 (refY κ d s R)):=by
  apply Metric.tendsto_nhds.mpr
  intro ρ p
  obtain ⟨δ,δ0,D⟩:=actual_inner_limit H R0 S CC mass (show 0<ρ^2 by positivity)
  filter_upwards [eventually_physical H,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds δ0)] with ε E (L:ε<δ)
  rw [actual_hotEF c s H S E.1 E.2,dist_eq_norm]
  have b:energy R (scaledY ε κ K (c ε) s E.1 H E.2 S R-refY κ d s R)
      (scaledD ε κ K (c ε) s E.1 H E.2 S R-refD κ d s R)<ρ^2:=
    D ε E.1 L E.2 R ⟨R0.le,le_rfl⟩
  have e:‖scaledY ε κ K (c ε) s E.1 H E.2 S R-refY κ d s R‖^2<ρ^2:=by
    rw [Complex.sq_norm]
    exact (component_control R0.le b).1
  exact lt_of_not_ge (fun t=>not_lt_of_ge (pow_le_pow_left₀ p.le t 2) e)

lemma optical_tendsto {κ R:ℝ} (H:0<κ) (R0:0<R):
    Tendsto (fun ε=>scaledDepth ε κ R) (𝓝[>](0:ℝ)) (𝓝 (refDepth κ R)):=by
  apply Metric.tendsto_nhds.mpr
  intro ρ p
  obtain ⟨δ,δ0,D⟩:=actual_optical_limit H R0 (le_rfl: R≤R) p
  filter_upwards [eventually_physical H,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds δ0)] with ε E (L:ε<δ)
  simpa only [Real.dist_eq] using D ε E.1 L E.2 R ⟨le_rfl,le_rfl⟩

theorem actual_canonical_tendsto {κ K d R:ℝ} {s:ℂ} {c:ℝ→ℝ}
    (H:0<κ) (S:0≤s.re) (R0:0<R) (CC:Continuous c)
    (mass:V 3 K (c 0) 1=6*localMass d):
    Tendsto (fun ε=>hotCanonical κ K c s R ε H S) (𝓝[>](0:ℝ)) (𝓝 (radialWave κ d s R)):=by
  have T:=Complex.continuous_ofReal.continuousAt.tendsto.comp (optical_tendsto H R0)
  have T':=Complex.continuous_exp.continuousAt.tendsto.comp (T.const_mul (-s))
  have Y:=hotEF_tendsto H S R0 CC mass
  rw [←ref_canonical H d s]
  exact T'.mul Y

theorem true_plus_canonical_inner {κ K R:ℝ} {s:ℂ}
    (H:0<κ) (S:0≤s.re) (R0:0<R) (hK:0≤K):
    Tendsto (fun ε=>hotCanonical κ K (chargeRootP κ K) s R ε H S)
      (𝓝[>](0:ℝ)) (𝓝 (radialWave κ (dimP K) s R)):=
  actual_canonical_tendsto H S R0 (roots_continuous κ K).1 (physical_masses (κ:=κ) hK).1

theorem true_minus_canonical_inner {κ K R:ℝ} {s:ℂ}
    (H:0<κ) (S:0≤s.re) (R0:0<R) (hK:0≤K):
    Tendsto (fun ε=>hotCanonical κ K (chargeRootM κ K) s R ε H S)
      (𝓝[>](0:ℝ)) (𝓝 (radialWave κ (dimM K) s R)):=
  actual_canonical_tendsto H S R0 (roots_continuous κ K).2 (physical_masses (κ:=κ) hK).2

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
