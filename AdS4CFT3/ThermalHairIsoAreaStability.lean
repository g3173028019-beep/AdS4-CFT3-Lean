import AdS4CFT3.ThermalHairIsoAreaRegular
import AdS4CFT3.ThermalHairRedshiftUV
import AdS4CFT3.ThermalHairIsoAreaSusceptibility
import AdS4CFT3.ThermalHairMorseIndex

/-!
# Variational stability and its sharp threshold on actual finite hair

For the genuine regular R=1 solution the source-normalized nodeless
mode is a fully coupled zero-charge Jacobi tangent. This is sufficient
for a sharp lower bound on *all* finite-energy radial trials of its
static reduced form, not just on the perturbations used to construct
the reference. At the actual mixed boundary of the background the form
is positive definite for small nonzero amplitudes, g≥0, γ>0.
This proves neither an angular nor a Lorentzian spectral claim.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qIsoAreaForm (μ κ g γ a α : ℝ) (u : ℝ → ℝ) :=
  qBFRadialForm μ κ α (qIsoAreaRedshift g γ a) (qIsoAreaBlack g γ a) (qIsoAreaJacobiPotential g γ a) u

/-- All the regularity, positivity, horizon and ultraviolet hypotheses
of the ground-state transform are now consequences of the *actual*
C42 nonlinear solution. -/
theorem actual_isoareal_stability_reference {μ γ : ℝ} (U : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, QBFStabilityReference 1 μ (qIsoAreaRedshift g γ a)
      (qIsoAreaBlack g γ a) (qIsoAreaJacobiPotential g γ a) (qIsoAreaTangentField g γ a)
      ⟨1,qIsoAreaNeutralRobin μ g γ a⟩ := by
  filter_upwards [qIsoArea_path g γ,actual_fixed_area_tangent_trace U g γ,actual_fixed_area_jacobi Y g,
    actual_fixed_area_tangent_nodeless g γ,(qIsoAreaSourceZ_C1 g γ).eventually (by decide),
    actual_isoareal_principal_trace U g γ] with a p tr m n s uv
  have A := p.2.self_of_nhds
  have K := qAreal_principal_regular A
  have D := s.differentiableAt one_ne_zero
  refine ⟨U,one_ne_zero,tr,m,fun r h => (n r h.le).ne',fun r h => (K.1 r h).le,K.2,
    qAreal_jacobi_cont A,qIsoAreaTangent_deriv_cont D,uv,?_⟩
  obtain ⟨df,fH,dH⟩ := qIsoAreaTangent_horizon D
  have C := qWPL_limitH (b:=a) (R:=fun _ => 1) (a:=id) γ (qIsoAreaY g γ) zero_lt_one
  have e := Real.continuous_exp.continuousAt.tendsto.comp C.neg
  exact ⟨_,_,df,(n 1 le_rfl).ne',e,qWPM_black_limitH (b:=a) (R:=fun _ => 1) (a:=id)
    (c:=fun _ => 0) g γ (qIsoAreaY g γ) zero_lt_one,fH,dH⟩

/-- Coupling-by-coupling characterization for a *given* finite hairy
background. The test space is not restricted to linearized solutions. -/
theorem actual_isoareal_sharp_robin {μ γ : ℝ} (U : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι → ℝ},
      Tendsto lo l (𝓝[>](1:ℝ)) → Tendsto hi l atTop → ∀ κ : ℝ,
      (∀ (u : ℝ → ℝ) (α β E : ℝ), QBFQuadraticTrial 1 μ u α β →
        Tendsto (fun i => qIsoAreaForm μ κ g γ a α u (lo i) (hi i)) l (𝓝 E) → 0≤E)
      ↔ qIsoAreaNeutralRobin μ g γ a≤κ := by
  filter_upwards [actual_isoareal_stability_reference U Y g] with a A
  intro ι l _ lo hi L H κ
  simpa only [div_one,qIsoAreaForm] using bf_nonnegative_form_iff_robin (κ:=κ) A L H

/-- The critical zero space is exactly the actual regular tangent
on the exterior. No energy-lowering source-free exceptional mode is
lost in the logarithmic branch of the boundary data. -/
theorem actual_isoareal_threshold_kernel {ι : Type*} {l : Filter ι} [NeBot l]
    {μ γ : ℝ} (U : 0<μ) (Y : γ≠0) (g : ℝ) {lo hi : ι → ℝ}
    (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ {u : ℝ → ℝ} {α β E : ℝ}, QBFQuadraticTrial 1 μ u α β →
      Tendsto (fun i => qIsoAreaForm μ (qIsoAreaNeutralRobin μ g γ a) g γ a α u (lo i) (hi i)) l (𝓝 E) →
      (E=0 ↔ ∃ c, ∀ r, 1<r → u r=c*qIsoAreaTangentField g γ a r) := by
  filter_upwards [actual_isoareal_stability_reference U Y g,qIsoArea_on_shell g γ] with a A S
  intro u α β E T Q
  exact bf_threshold_nullspace A T (fun r p => ((qAreal_principal_regular S).1 r p).ne') (by simp) L H Q

/-- Exact lower bound on the finite-energy limit at the background's
own boundary coupling. Its boundary part scales as 2 B a² α² and the
ground mode attains it. -/
theorem actual_isoareal_physical_lower_bound {ι : Type*} {l : Filter ι} [NeBot l]
    {μ γ : ℝ} (U : 0<μ) (Y : γ≠0) (g : ℝ) {lo hi : ι → ℝ}
    (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ {u : ℝ → ℝ} {α β E : ℝ}, QBFQuadraticTrial 1 μ u α β →
      Tendsto (fun i => qIsoAreaForm μ (qIsoAreaRobin μ g γ a) g γ a α u (lo i) (hi i)) l (𝓝 E) →
      (a^2*qIsoAreaGapCoeff g γ a)*α^2≤E := by
  filter_upwards [actual_isoareal_stability_reference U Y g,qIsoArea_gap_split U g γ] with a A B
  intro u α β E T Q
  rw [←B]
  simpa only [div_one] using bf_sharp_robin_lower_bound A T L H Q

/-- Strict radial finite-energy positivity at the genuine physical
mixed boundary: only the identically zero exterior trial can vanish
in energy. This is not a uniform coercive spectral gap. -/
theorem actual_finite_hair_static_positive {ι : Type*} {l : Filter ι} [NeBot l]
    {μ g γ : ℝ} (U : 0<μ) (G : 0≤g) (Y : 0<γ) {lo hi : ι → ℝ}
    (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {u : ℝ → ℝ} {α β E : ℝ}, QBFQuadraticTrial 1 μ u α β →
      Tendsto (fun i => qIsoAreaForm μ (qIsoAreaRobin μ g γ a) g γ a α u (lo i) (hi i)) l (𝓝 E) →
      0≤E ∧ (E=0 ↔ ∀ r, 1<r → u r=0) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_isoareal_stability_reference U Y.ne' g),
    eventually_nhdsWithin_of_eventually_nhds (qIsoArea_on_shell g γ),actual_isoareal_robin_above_neutral U G Y]
    with a A S K
  intro u α β E T Q
  have k : (⟨1,qIsoAreaNeutralRobin μ g γ a⟩ : QBFTrace).response /
      (⟨1,qIsoAreaNeutralRobin μ g γ a⟩ : QBFTrace).source<qIsoAreaRobin μ g γ a := by simpa using K
  have Z := (bf_nonnegative_form_iff_robin A L H).2 k.le u α β E T Q
  exact ⟨Z,bf_supercritical_zero_iff A T (fun r p => ((qAreal_principal_regular S).1 r p).ne') k L H Q⟩

#print axioms actual_isoareal_stability_reference
#print axioms actual_isoareal_sharp_robin
#print axioms actual_finite_hair_static_positive
end
end AdS4CFT3.Scalar.Thermal
