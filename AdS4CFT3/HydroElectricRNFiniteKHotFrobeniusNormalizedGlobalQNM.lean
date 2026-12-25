import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedSourceFourth
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedSpectrum
/-!
# Genuine normalized pole mode, without any special-point exception
Any zero of the actual normalized source in the proved half-strip,
including s=−b if it were to be a zero, has nonzero UV value and
finite true pole order. The same root gives an actual complete
source-free original EF perturbation; a cancelled unnormalized
Darboux source zero by itself does not qualify.
-/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

theorem actual_normalized_positive_root_full_mode (F:PhysicalFamily) {s:ℂ}
    (S:s∈incomingOpenHalfStrip F.a)
    (Z:normalizedPolarSource F.a F.K (rootP F.a F.K) F.apos.le F.hot s=0):
    s.re<0∧(∃n:ℕ,0<n∧meromorphicOrderAt
      (normalizedPolarResponse F.a F.K (rootP F.a F.K) F.apos.le F.hot) s= -(n:ℤ))∧
      ∃ψ ψd v vd:ℝ→ℂ,ContinuedNormalizableEF F s ψ ψd v vd:=by
  obtain ⟨rp,rm⟩:=roots F.apos.le F.Kpos.le
  have A:=normalized_root_pole F.apos F.hot F.Kpos rp S Z
  have V:=normalized_value_at_root F.apos F.hot F.Kpos rp S Z
  obtain ⟨B,_,U,R⟩:=actual_normalized_global_polar F.apos F.hot F.Kpos rp S
  have C:=normalized_global_fourth F.apos F.hot F.Kpos rp S
  have D:=incoming_zero_polar_fourth F.apos F.hot F.Kpos rm S
  have R0:robin F.K (rootM F.a F.K) s (fun _=>0) (fun _=>0)=0:=by simp [robin]
  have Q:=actual_source_free_invariants F.apos.le F.Kpos B D.second.regular
    (R.trans Z) R0 (Or.inl (U ▸ V))
  have T:=actual_continued_invariant_fourth F.apos.le F.Kpos C D
  exact ⟨A.1,A.2,_,_,_,_,continued_full_normalizable_EF F T Q.2.2.2 Q.2.1 Q.2.2.1⟩

theorem actual_normalized_negative_root_full_mode (F:PhysicalFamily) {s:ℂ}
    (S:s∈incomingOpenHalfStrip F.a)
    (Z:normalizedPolarSource F.a F.K (rootM F.a F.K) F.apos.le F.hot s=0):
    s.re<0∧(∃n:ℕ,0<n∧meromorphicOrderAt
      (normalizedPolarResponse F.a F.K (rootM F.a F.K) F.apos.le F.hot) s= -(n:ℤ))∧
      ∃ψ ψd v vd:ℝ→ℂ,ContinuedNormalizableEF F s ψ ψd v vd:=by
  obtain ⟨rp,rm⟩:=roots F.apos.le F.Kpos.le
  have A:=normalized_root_pole F.apos F.hot F.Kpos rm S Z
  have V:=normalized_value_at_root F.apos F.hot F.Kpos rm S Z
  obtain ⟨B,_,U,R⟩:=actual_normalized_global_polar F.apos F.hot F.Kpos rm S
  have C:=incoming_zero_polar_fourth F.apos F.hot F.Kpos rp S
  have D:=normalized_global_fourth F.apos F.hot F.Kpos rm S
  have R0:robin F.K (rootP F.a F.K) s (fun _=>0) (fun _=>0)=0:=by simp [robin]
  have Q:=actual_source_free_invariants F.apos.le F.Kpos C.second.regular B
    R0 (R.trans Z) (Or.inr (U ▸ V))
  have T:=actual_continued_invariant_fourth F.apos.le F.Kpos C D
  exact ⟨A.1,A.2,_,_,_,_,continued_full_normalizable_EF F T Q.2.2.2 Q.2.1 Q.2.2.1⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
