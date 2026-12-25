import AdS4CFT3.DiskQESAngularRadialMixedEndpoint
import AdS4CFT3.DiskQESAngularPositiveFiniteAssembly

/-!
# Every true Fourier band with nonnegative incoming mode numbers

For all-positive inputs the exceptional lower resonance estimate
is mandatory. When a zero-frequency input occurs, its actual
zero center gradient gives the correct radial/dipole/ordinary
output condition directly. Both use the same literal signed
mixed Euler sources and frequencies of the physical graph.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular

theorem nonnegative_band_endpoint {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : NonnegativeLeadingMode n j u) (L : NonnegativeLeadingMode m l v)
    (H : NonnegativeLeadingMode k h z) (b : Fin 4):
    MixedOutputEndpoint (mixedBandFreq n m k b:ℝ) (positiveBandSource n m k u v z b) := by
  by_cases E:n=0∨m=0∨k=0
  · fin_cases b
    · simp [positiveBandSource];rw [positive_mixed_max_source_eq]
      exact mixed_endpoint_of_radial_factor J L H _ _ _ E
    · simp [positiveBandSource];rw [positive_mixed_minus_source_eq]
      exact mixed_endpoint_of_radial_factor J L H _ _ _ E
    · simp [positiveBandSource];rw [positive_mixed_alt_plus_source_eq]
      exact mixed_endpoint_of_radial_factor J L H _ _ _ E
    · simp [positiveBandSource];rw [positive_mixed_alt_minus_source_eq]
      exact mixed_endpoint_of_radial_factor J L H _ _ _ E
  · have N:0<n:=by omega
    have M:0<m:=by omega
    have K:0<k:=by omega
    exact positive_band_endpoint (J.toPositive N) (L.toPositive M) (H.toPositive K) b

#print axioms nonnegative_band_endpoint
end AdS4CFT3.DiskQES.Angular
