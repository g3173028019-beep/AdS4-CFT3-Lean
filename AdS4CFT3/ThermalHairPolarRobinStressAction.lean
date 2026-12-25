import AdS4CFT3.ThermalHairPolarUVAllStressReadouts
import AdS4CFT3.ThermalHairPolarUVTraceContact

/-!
# Dirichlet versus fixed double-trace stress: the missing isotropic contact

The input is the standard Dirichlet scalar variational pairing 2γB δA,
with j=κA−B. The generating function below is verified rather than
assigning an unstated sign to the Legendre transform. Variation of the
same local action density with respect to the area supplies its pressure
term and the opposite energy shift. No off-shell equality of generating
functionals or absolute gravitational normalization is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV.Ensemble
open Set Filter Hamilton Real
open scoped Topology

def localAction (γ : ℝ) (κ A B : ℂ) := -2*(γ:ℂ)*A*B+(γ:ℂ)*κ*A^2
def localVariation (γ : ℝ) (κ A B α β : ℂ) := 2*(γ:ℂ)*((κ*A-B)*α-A*β)
def source (κ A B : ℂ) := κ*A-B

theorem generating_jet {γ : ℝ} {κ A B : ℝ→ℂ} {r : ℝ} {k₁ α β : ℂ}
    (K : HasDerivAt κ k₁ r) (H : HasDerivAt A α r) (T : HasDerivAt B β r) :
    HasDerivAt (fun r=>localAction γ (κ r) (A r) (B r))
      (localVariation γ (κ r) (A r) (B r) α β+(γ:ℂ)*(A r)^2*k₁) r := by
  have J:=((H.const_mul (-2*(γ:ℂ))).fun_mul T).fun_add ((K.const_mul (γ:ℂ)).fun_mul (H.fun_pow 2))
  apply J.congr_deriv
  dsimp [localVariation];ring

/-- At fixed coupling, the conjugate to j is +2γA. This fixes which
Legendre transform is appropriate for the existing Robin-source sign. -/
theorem generating_pair (γ : ℝ) (κ A B α β : ℂ) :
    2*(γ:ℂ)*B*α+localVariation γ κ A B α β=2*(γ:ℂ)*A*source κ α β := by
  dsimp [localVariation,source];ring

/-- The scalar-independent metric variation of √|g| times the
generating term is isotropic; the volume derivative and the scalar
derivative are explicitly kept apart. -/
theorem density_variation {γ : ℝ} {vol κ A B : ℝ→ℂ} {r : ℝ} {q α β : ℂ}
    (V : HasDerivAt vol q r) (K : HasDerivAt κ 0 r) (H : HasDerivAt A α r) (T : HasDerivAt B β r) :
    HasDerivAt (fun s=>vol s*localAction γ (κ s) (A s) (B s))
      (q*localAction γ (κ r) (A r) (B r)+vol r*localVariation γ (κ r) (A r) (B r) α β) r := by
  simpa only [mul_zero,add_zero] using V.fun_mul (generating_jet K H T)

theorem Robin_pressure (γ lam : ℝ) (κ z σ J A B α β : ℂ) :
    pressureLimit γ lam z σ J B α+localVariation γ κ A B α β=
      (1+(lam:ℂ)/2)*σ-z*J+2*(γ:ℂ)*A*source κ α β := by
  dsimp [pressureLimit,localVariation,source];ring

theorem Robin_energy_constraint (γ lam : ℝ) (κ z m J E A B α β : ℂ) :
    weightedEnergyLimit γ lam z m J E B α-z*localVariation γ κ A B α β=
      (lam:ℂ)*J-2*z*m*E-z*(2*(γ:ℂ)*A*source κ α β) := by
  dsimp [weightedEnergyLimit,localVariation,source];ring

theorem Robin_trace (γ : ℝ) (κ A B α β : ℂ) :
    anomaly γ A B α β+3*localVariation γ κ A B α β=
      2*(γ:ℂ)*(A*α+(3/2)*(source κ A B*α+A*source κ α β)) := by
  dsimp [anomaly,localVariation,source];ring

theorem source_free_trace (γ : ℝ) (κ A B α β : ℂ) (equilibrium : source κ A B=0) (wave : source κ α β=0) :
    anomaly γ A B α β+3*localVariation γ κ A B α β=2*(γ:ℂ)*A*α := by
  rw [Robin_trace,equilibrium,wave];ring

/-- Under B↦B+ℓA, β↦β+ℓα and κ↦κ+ℓ, the genuine Robin
energy, pressure, trace, scalar source and conjugate do not run.
The Dirichlet contact does run and is exactly canceled by the generator. -/
theorem running_generator (γ : ℝ) (κ A B α β ℓ : ℂ) :
    source (κ+ℓ) A (B+ℓ*A)=source κ A B ∧
    localAction γ (κ+ℓ) A (B+ℓ*A)=localAction γ κ A B-(γ:ℂ)*ℓ*A^2 ∧
    localVariation γ (κ+ℓ) A (B+ℓ*A) α (β+ℓ*α)=localVariation γ κ A B α β-2*(γ:ℂ)*ℓ*A*α := by
  dsimp [source,localAction,localVariation];refine ⟨?_,?_,?_⟩ <;> ring

theorem running_stress (γ lam : ℝ) (κ z m σ J E A B α β ℓ : ℂ) :
    let κ':=κ+ℓ;let B':=B+ℓ*A;let β':=β+ℓ*α
    pressureLimit γ lam z σ J B' α+localVariation γ κ' A B' α β'=
      pressureLimit γ lam z σ J B α+localVariation γ κ A B α β ∧
    weightedEnergyLimit γ lam z m J E B' α-z*localVariation γ κ' A B' α β'=
      weightedEnergyLimit γ lam z m J E B α-z*localVariation γ κ A B α β ∧
    anomaly γ A B' α β'+3*localVariation γ κ' A B' α β'=
      anomaly γ A B α β+3*localVariation γ κ A B α β := by
  dsimp only
  rw [Robin_pressure,Robin_pressure,Robin_energy_constraint,Robin_energy_constraint,Robin_trace,Robin_trace]
  dsimp [source];refine ⟨?_,?_,?_⟩ <;> ring

#print axioms density_variation
#print axioms running_stress
end AdS4CFT3.Scalar.Thermal.Polar.UV.Ensemble

