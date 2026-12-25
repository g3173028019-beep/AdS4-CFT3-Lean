import AdS4CFT3.ThermalHairPositiveChannel

/-!
# Nonconstant angular scalar channels do not turn marginal at the first bald transition

The static KG expression on the Schwarzschild warped product is
r⁻²[∂r(r²F∂r)+Δ_Σ]−m². Angular geometry enters only through an
eigenfunction Δ_ΣY=−λY, with λ>0; no complete spectrum or spectral
gap of the compact hyperbolic quotient is assumed. Positive λ makes
the radial scalar energy strictly positive even *at* the λ=0 threshold.
We make no angular reduction of the coupled metric perturbations of
a nonzero-hair saddle.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qSchwAngularPotential (lam r : ℝ) := qSchwPotential r+lam

/-- Density (multiplied by r²) of the separated static KG equation. -/
def qSchwAngularResidual (R lam : ℝ) (u : ℝ→ℝ) (r : ℝ) :=
  deriv (fun z=>z^2*qSchwF R z*deriv u z) r-qSchwAngularPotential lam r*u r

def qSchwProductResidual {X : Type*} (R : ℝ) (u : ℝ→ℝ) (Y ΔY : X→ℝ) (r : ℝ) (x : X) :=
  deriv (fun z=>z^2*qSchwF R z*deriv (fun v=>u v*Y x) z) r+
    u r*ΔY x-qSchwPotential r*(u r*Y x)

/-- Local separation in the given warped-product KG expression;
the relative sign is fixed by the positive horizon Laplacian. -/
theorem bald_angular_KG_factorization {X : Type*} {lam : ℝ} (R : ℝ) (u : ℝ→ℝ) {Y ΔY : X→ℝ}
    (H : ∀ x, ΔY x= -lam*Y x) (r : ℝ) (x : X) :
    qSchwProductResidual R u Y ΔY r x=qSchwAngularResidual R lam u r*Y x := by
  unfold qSchwProductResidual qSchwAngularResidual qSchwAngularPotential
  have E : (fun z=>z^2*qSchwF R z*deriv (fun v=>u v*Y x) z)=
      (fun z=>(z^2*qSchwF R z*deriv u z)*Y x) := by
    funext z; rw [deriv_mul_const_field]; ring
  rw [E,deriv_mul_const_field,H x]; ring

theorem bald_angular_KG_iff {X : Type*} {lam : ℝ} (R : ℝ) (u : ℝ→ℝ) {Y ΔY : X→ℝ}
    (H : ∀ x, ΔY x= -lam*Y x) (N : ∃ x, Y x≠0) (r : ℝ) :
    (∀ x, qSchwProductResidual R u Y ΔY r x=0) ↔ qSchwAngularResidual R lam u r=0 := by
  constructor
  · intro P; obtain ⟨x,n⟩:=N
    exact (mul_eq_zero.mp ((bald_angular_KG_factorization R u H r x).symm.trans (P x))).resolve_right n
  · intro P x; rw [bald_angular_KG_factorization R u H,P,zero_mul]

def qSchwAngularForm (R μ κ lam α : ℝ) (u : ℝ→ℝ) :=
  qBFRadialForm μ κ α (fun _=>1) (qSchwF R) (qSchwAngularPotential lam) u

/-- A positive horizon eigenmode cannot be marginal at or above the
actual radius-dependent κ threshold. Any finite-energy nonzero
exterior test in that channel has positive renormalized energy. -/
theorem actual_bald_positive_angular_channels {μ : ℝ} (M : 0<μ) :
    ∀ᶠ τ : ℝ in 𝓝 2, ∀ {lam κ : ℝ}, 0<lam → qCriticalThermal μ τ≤κ →
      ∀ {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι→ℝ}, Tendsto lo l (𝓝[>](qVacR τ)) → Tendsto hi l atTop →
      ∀ {u : ℝ→ℝ} {α β E : ℝ}, QBFQuadraticTrial (qVacR τ) μ u α β →
      Tendsto (fun i=>qSchwAngularForm (qVacR τ) μ κ lam α u (lo i) (hi i)) l (𝓝 E) →
      0≤E ∧ ((∃ r, qVacR τ<r ∧ u r≠0) → 0<E) := by
  filter_upwards [actual_vacuum_thermal_reference M] with τ R
  intro lam κ w k ι l _ lo hi L H u α β E V Q
  have C : (qSchwTrace (qVacR τ) μ).response/(qSchwTrace (qVacR τ) μ).source≤κ := by
    rw [qSchwTrace_ratio (qVacR_positive τ) μ]; exact k
  obtain ⟨N,Z⟩ := bf_positive_channel_strict (W:=fun _=>lam) R V continuousOn_const (fun _ _=>w.le) C L H Q
  refine ⟨N,?_⟩; rintro ⟨r,h,n⟩
  apply lt_of_le_of_ne N
  intro X
  exact (mul_pos w (sq_pos_of_ne_zero n)).ne' (Z X.symm r h)

theorem actual_critical_no_positive_angular_null {μ : ℝ} (M : 0<μ) {lam : ℝ} (Q : 0<lam)
    {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι→ℝ} (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop)
    {u : ℝ→ℝ} {α β E : ℝ} (T : QBFQuadraticTrial 1 μ u α β)
    (F : Tendsto (fun i=>qSchwAngularForm 1 μ (qCritical μ) lam α u (lo i) (hi i)) l (𝓝 E))
    (N : ∃ r, 1<r ∧ u r≠0) : 0<E := by
  have Z := (actual_bald_positive_angular_channels M).self_of_nhds (κ:=qCritical μ) Q
  rw [qCriticalThermal_two,qVacR_two] at Z
  exact (Z le_rfl L H T F).2 N

#print axioms bald_angular_KG_factorization
#print axioms actual_critical_no_positive_angular_null
end
end AdS4CFT3.Scalar.Thermal
