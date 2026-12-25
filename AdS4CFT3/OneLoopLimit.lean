import AdS4CFT3.OneLoopDomination
import AdS4CFT3.OriginalLimit
/-! # Ordered mode, Abel-regulator, and large-rank limits
At a fixed positive Abel regulator remove the angular-mode cutoff. At each
finite rank take ε↓0. Only then take N→∞. Neither a diagonal limit nor an
interchange of any two limits is asserted.
-/
noncomputable section
namespace AdS4CFT3.OneLoop
open Filter AdS4CFT3.QuantumGas AdS4CFT3.Oscillatory
open scoped Topology
def modeAbelPartition (k n : ℕ) : ℂ :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε => limUnder atTop (fun M : ℕ => cutoffPartition k n M ε))
theorem modeAbelPartition_eq {k : ℕ} (hk : 0<k) (n : ℕ) :
    modeAbelPartition k n = (reducedPartition k n:ℂ) := by
  apply Filter.Tendsto.limUnder_eq
  apply (original_to_reduced hk n).congr'
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε he
  exact (cutoffPartition_limit k n he).limUnder_eq.symm
theorem mode_free_energy_large_N {k : ℕ} (hk : 0<k) :
    Tendsto (fun n : ℕ => -Real.log (modeAbelPartition k n).re/((n:ℝ)*Real.sqrt n))
      atTop (𝓝 ((Real.pi/3)*Real.sqrt (2*(k:ℝ)))) := by
  simpa only [modeAbelPartition_eq hk,Complex.ofReal_re] using reduced_partition_large_N hk
theorem mode_to_bulk_ratio {k : ℕ} (hk : 0<k) (R ell : ℕ → ℝ)
    (hR : ∀ n, 0<n → 0<R n) (he : ∀ n, 0<n → 0<ell n)
    (hflux : ∀ n, 0<n → (6/R n)*((R n)^7*AdS4CFT3.Gravity.unitLensVolume k) =
      (2*Real.pi*ell n)^6*(n:ℝ)) :
    Tendsto (fun n : ℕ => -Real.log (modeAbelPartition k n).re /
      (Real.pi*(R n/2)^2/(2*AdS4CFT3.Gravity.reducedNewton (ell n) (R n) k))) atTop (𝓝 1) := by
  simpa only [modeAbelPartition_eq hk,Complex.ofReal_re] using quantum_to_bulk_ratio hk R ell hR he hflux
#print axioms modeAbelPartition_eq
#print axioms mode_to_bulk_ratio
end AdS4CFT3.OneLoop
