import AdS4CFT3.ThermalHairBaldBFAngularHighFrequencyCutoff
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite positive-harmonic real instability spectrum on a compact surface

Use the standard compact-Laplacian input as an enumerated sequence
of positive eigenvalues tending to infinity (including multiplicity).
For a fixed real Robin coupling, the indices admitting a true regular
positive-growth scalar mode, and those admitting any real z≥0 mode,
are both finite. Each unstable angular index contributes exactly one
positive growth rate. The theorem does not assert such a compact
Laplace enumeration without the corresponding geometric hypotheses.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem finite_nonnegative_scalar_harmonics {μ κ : ℝ} (mp : 0<μ)
    (eigen : ℕ→ℝ) (L : Tendsto eigen atTop atTop):
    Set.Finite {n : ℕ| ∃z≥0,Nonempty (RegularPhysicalMode (eigen n) z μ κ)}:=by
  obtain ⟨a,ap,H⟩:=sufficiently_high_angular_modes_real_stable (κ:=κ) mp
  obtain ⟨N,hN⟩:=eventually_atTop.mp (tendsto_atTop.mp L a)
  refine (Set.finite_Iio_nat N).subset ?_
  intro n h
  change ∃z≥0,Nonempty (RegularPhysicalMode (eigen n) z μ κ) at h
  obtain ⟨z,zp,M⟩:=h
  change n<N
  by_contra! hn
  exact (H (eigen n) (hN n hn) z zp).false M.some

theorem finite_strictly_growing_scalar_harmonics {μ κ : ℝ} (mp : 0<μ)
    (eigen : ℕ→ℝ) (L : Tendsto eigen atTop atTop):
    Set.Finite {n : ℕ| ∃z>0,Nonempty (RegularPhysicalMode (eigen n) z μ κ)}:=by
  refine (finite_nonnegative_scalar_harmonics (κ:=κ) mp eigen L).subset ?_
  intro n h
  obtain ⟨z,zp,M⟩:=h
  exact ⟨z,zp.le,M⟩

theorem each_unstable_harmonic_one_rate {μ κ : ℝ} (mp : 0<μ)
    (eigen : ℕ→ℝ) (positive : ∀n,0<eigen n) {n : ℕ}
    (H : ∃z>0,Nonempty (RegularPhysicalMode (eigen n) z μ κ)):
    ∃! z : ℝ,0<z ∧ Nonempty (RegularPhysicalMode (eigen n) z μ κ):=by
  obtain ⟨z,zp,⟨M⟩⟩:=H
  have C:=physical_real_robin_mode_classification (positive n) zp mp M.KG M.regularField M.regularNormal
    M.horizonField M.horizonNormal M.BF M.nontrivial M.robin
  exact (exact_positive_physical_spectrum (positive n) mp).mpr C.2

#print axioms finite_nonnegative_scalar_harmonics
#print axioms finite_strictly_growing_scalar_harmonics
#print axioms each_unstable_harmonic_one_rate
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
