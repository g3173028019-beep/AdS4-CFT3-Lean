import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripUVUniqueness
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripMeromorphic
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarActualRootMode
/-!
# Actual all-K polar QNM theorem on the half-strip

Every zero of either true global incoming Robin source, except
the possibly degenerate b+s=0 Darboux point, has nonzero UV value
by the ordinary UV Cauchy uniqueness theorem. Its true response
has a pole of exactly the source multiplicity. The same field
provides a nontrivial original source-free physical perturbation
with the actual closed EF Einstein–Maxwell equations. This is
not just a formal axial source determinant or a small-K claim.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

lemma incoming_global_root_pole {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a)
    (Z:incomingGlobalPolarSource a K c ha.le hot s=0) (N:(b K c:ℂ)+s≠0):
    s.re<0 ∧ ∃n:ℕ,0<n∧meromorphicOrderAt (incomingGlobalPolarResponse a K c ha.le hot) s= -(n:ℤ):=by
  have V:=incoming_global_value_at_root ha hot K0 Rt S Z N
  refine ⟨?_,incoming_global_pole_order ha hot K0 Rt S Z V⟩
  by_contra! P
  exact (incoming_global_polar_causal ha hot K0 Rt (show s∈closedRight from P) N).1 Z

lemma incoming_global_polar_fourth {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    let Y:=partnerY a K c s (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s)
    let D:=partnerD a K c s (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s)
    RegularFourth a K c s Y D (filledAccel a K c s Y D) (masterThird a K c s Y D)
      (masterFourth a K c s Y D):=by
  let A:=frequencyChart a K c ha.le hot s
  have P:s∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot S
  simpa only [one_mul,chartPolarY,chartPolarD,A,incomingGlobalY,incomingGlobalD] using actual_incoming_polar_scaled_fourth ha hot K0 Rt A P 1

lemma incoming_zero_polar_fourth {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    RegularFourth a K c s (fun _=>0) (fun _=>0)
      (filledAccel a K c s (fun _=>0) (fun _=>0))
      (masterThird a K c s (fun _=>0) (fun _=>0))
      (masterFourth a K c s (fun _=>0) (fun _=>0)):=by
  let A:=frequencyChart a K c ha.le hot s
  have P:s∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot S
  simpa only [zero_mul] using actual_incoming_polar_scaled_fourth ha hot K0 Rt A P 0

theorem actual_incoming_positive_root_full_mode (F:PhysicalFamily) {s:ℂ}
    (S:s∈incomingOpenHalfStrip F.a)
    (Z:incomingGlobalPolarSource F.a F.K (rootP F.a F.K) F.apos.le F.hot s=0)
    (N:(b F.K (rootP F.a F.K):ℂ)+s≠0):
    s.re<0 ∧ (∃n:ℕ,0<n∧meromorphicOrderAt
      (incomingGlobalPolarResponse F.a F.K (rootP F.a F.K) F.apos.le F.hot) s= -(n:ℤ)) ∧
      ∃ψ ψd v vd:ℝ→ℂ,ContinuedNormalizableEF F s ψ ψd v vd:=by
  obtain ⟨rp,rm⟩:=roots F.apos.le F.Kpos.le
  have A:=incoming_global_root_pole F.apos F.hot F.Kpos rp S Z N
  have V:=incoming_global_value_at_root F.apos F.hot F.Kpos rp S Z N
  obtain ⟨B,_,U,R⟩:=actual_incoming_global_polar F.apos F.hot F.Kpos rp S
  have C:=incoming_global_polar_fourth F.apos F.hot F.Kpos rp S
  have D:=incoming_zero_polar_fourth F.apos F.hot F.Kpos rm S
  have R0:robin F.K (rootM F.a F.K) s (fun _=>0) (fun _=>0)=0:=by simp [robin]
  have Q:=actual_source_free_invariants F.apos.le F.Kpos B D.second.regular
    (R.trans Z) R0 (Or.inl (U ▸ V))
  have T:=actual_continued_invariant_fourth F.apos.le F.Kpos C D
  exact ⟨A.1,A.2,_,_,_,_,continued_full_normalizable_EF F T Q.2.2.2 Q.2.1 Q.2.2.1⟩

theorem actual_incoming_negative_root_full_mode (F:PhysicalFamily) {s:ℂ}
    (S:s∈incomingOpenHalfStrip F.a)
    (Z:incomingGlobalPolarSource F.a F.K (rootM F.a F.K) F.apos.le F.hot s=0)
    (N:(b F.K (rootM F.a F.K):ℂ)+s≠0):
    s.re<0 ∧ (∃n:ℕ,0<n∧meromorphicOrderAt
      (incomingGlobalPolarResponse F.a F.K (rootM F.a F.K) F.apos.le F.hot) s= -(n:ℤ)) ∧
      ∃ψ ψd v vd:ℝ→ℂ,ContinuedNormalizableEF F s ψ ψd v vd:=by
  obtain ⟨rp,rm⟩:=roots F.apos.le F.Kpos.le
  have A:=incoming_global_root_pole F.apos F.hot F.Kpos rm S Z N
  have V:=incoming_global_value_at_root F.apos F.hot F.Kpos rm S Z N
  obtain ⟨B,_,U,R⟩:=actual_incoming_global_polar F.apos F.hot F.Kpos rm S
  have C:=incoming_zero_polar_fourth F.apos F.hot F.Kpos rp S
  have D:=incoming_global_polar_fourth F.apos F.hot F.Kpos rm S
  have R0:robin F.K (rootP F.a F.K) s (fun _=>0) (fun _=>0)=0:=by simp [robin]
  have Q:=actual_source_free_invariants F.apos.le F.Kpos C.second.regular B
    R0 (R.trans Z) (Or.inr (U ▸ V))
  have T:=actual_continued_invariant_fourth F.apos.le F.Kpos C D
  exact ⟨A.1,A.2,_,_,_,_,continued_full_normalizable_EF F T Q.2.2.2 Q.2.1 Q.2.2.1⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
