import AdS4CFT3.OscillatoryABJM
import AdS4CFT3.QuantumLimit
/-! # Sphere free energy from the original localized oscillatory model
Take ε↓0 at each finite rank first. No uniform-in-rank regulator limit,
localization from continuum quantum fields, or all-observable duality is asserted.
-/
noncomputable section
namespace AdS4CFT3.Oscillatory
open Filter AdS4CFT3.QuantumGas
open scoped Topology
/-- The symmetric Gaussian-Abel prescription applied to the original two-species integrand. -/
def abelPartition (k n : ℕ) : ℂ := limUnder (𝓝[>] (0:ℝ)) (original k n)
theorem abelPartition_eq {k : ℕ} (hk : 0<k) (n : ℕ) :
    abelPartition k n = (reducedPartition k n:ℂ) := (original_to_reduced hk n).limUnder_eq
theorem abelPartition_pos {k : ℕ} (hk : 0<k) (n : ℕ) :
    0<(abelPartition k n).re ∧ (abelPartition k n).im=0 := by
  rw [abelPartition_eq hk,←fredholm_eq_reduced hk]
  exact ⟨fredholm_pos hk n,rfl⟩
theorem localized_free_energy_large_N {k : ℕ} (hk : 0<k) :
    Tendsto (fun n : ℕ => -Real.log (abelPartition k n).re/((n:ℝ)*Real.sqrt n))
      atTop (𝓝 ((Real.pi/3)*Real.sqrt (2*(k:ℝ)))) := by
  simpa only [abelPartition_eq hk,Complex.ofReal_re] using reduced_partition_large_N hk
theorem localized_to_bulk_ratio {k : ℕ} (hk : 0<k) (R ell : ℕ → ℝ)
    (hR : ∀ n, 0<n → 0<R n) (he : ∀ n, 0<n → 0<ell n)
    (hflux : ∀ n, 0<n → (6/R n)*((R n)^7*AdS4CFT3.Gravity.unitLensVolume k) =
      (2*Real.pi*ell n)^6*(n:ℝ)) :
    Tendsto (fun n : ℕ => -Real.log (abelPartition k n).re /
      (Real.pi*(R n/2)^2/(2*AdS4CFT3.Gravity.reducedNewton (ell n) (R n) k))) atTop (𝓝 1) := by
  simpa only [abelPartition_eq hk,Complex.ofReal_re] using quantum_to_bulk_ratio hk R ell hR he hflux
#print axioms localized_free_energy_large_N
#print axioms localized_to_bulk_ratio
end AdS4CFT3.Oscillatory
