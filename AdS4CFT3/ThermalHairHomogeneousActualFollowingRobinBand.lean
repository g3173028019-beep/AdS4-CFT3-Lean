import AdS4CFT3.ThermalHairHomogeneousActualOuterRobinBands
import AdS4CFT3.ThermalHairHomogeneousFiniteInterlacingCount

/-!
# Every genuine homogeneous Dirichlet growth root labels exactly one following Robin root

The Dirichlet spectrum is finite. For each actual positive
root, select its next Dirichlet root if there is one; if not,
the interval is unbounded. Actual adjacent and final band
crossing theorems supply exactly one genuine Robin source
root. All such bands are disjoint by real ordering. This is
the physical adapter to the finite spectral count, with no
unproved dark-root exclusion.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_following_Robin_band_unique
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (D:Finset ℝ) (read:∀r:ℝ,r∈D↔0<r∧J.α (r:ℂ)=0)
    (κ:ℝ) {d:ℝ} (hd:d∈D):
    ∃!r:ℝ,followingHomogeneousBand D d r∧actualRobinSource κ J.α J.β (r:ℂ)=0:=by
  classical
  let F:=D.filter (fun e=>d<e)
  obtain ⟨dp,dd⟩:=(read d).mp hd
  by_cases hn:F.Nonempty
  · let e:=F.min' hn
    have ef:e∈F:=Finset.min'_mem _ _
    obtain ⟨ed,de⟩:=Finset.mem_filter.mp ef
    have min(r:ℝ)(hr:r∈D)(dr:d<r):e≤r:=Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr,dr⟩)
    have free(r:ℝ)(hr:r∈Ioo d e):J.α (r:ℂ)≠0:=by
      intro eq
      have rd:r∈D:=(read r).mpr ⟨dp.trans hr.1,eq⟩
      exact hr.2.not_ge (min r rd hr.1)
    obtain ⟨r,⟨re,W⟩,unique⟩:=J.actual_adjacent_Dirichlet_Robin_interlacing B T dp de dd
      ((read e).mp ed).2 free κ
    refine ⟨r,⟨⟨re.1,fun b bd dh=>re.2.trans_le (min b bd dh)⟩,W⟩,?_⟩
    intro t ht
    exact unique t ⟨⟨ht.1.1,ht.1.2 e ed de⟩,ht.2⟩
  · have free(r:ℝ)(dr:d<r):J.α (r:ℂ)≠0:=by
      intro eq
      exact hn ⟨r,Finset.mem_filter.mpr ⟨(read r).mpr ⟨dp.trans dr,eq⟩,dr⟩⟩
    obtain ⟨r,⟨dr,W⟩,unique⟩:=J.actual_final_Dirichlet_band_Robin_unique B T dp dd free κ
    refine ⟨r,⟨⟨dr,?_⟩,W⟩,?_⟩
    · intro e ed de
      exact (hn ⟨e,Finset.mem_filter.mpr ⟨ed,de⟩⟩).elim
    · intro t ht
      exact unique t ⟨ht.1.1,ht.2⟩

theorem ActualHomogeneousJostData.actual_following_Robin_count
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (D R:Finset ℝ) {κ:ℝ}
    (readD:∀r:ℝ,r∈D↔0<r∧J.α (r:ℂ)=0)
    (readR:∀r:ℝ,r∈R↔0<r∧actualRobinSource κ J.α J.β (r:ℂ)=0)
    (hne:D.Nonempty):
    (R.filter (fun r=>D.min' hne<r)).card=D.card:=by
  have disj:Disjoint D R:=by
    apply Finset.disjoint_left.mpr
    intro r d w
    obtain ⟨rp,D0⟩:=(readD r).mp d
    exact J.actual_Dirichlet_Robin_source_disjoint B T rp.le κ ⟨D0,((readR r).mp w).2⟩
  apply finite_following_interlacing_cardinality D R disj hne
  intro d hd
  obtain ⟨r,⟨hr,W⟩,unique⟩:=J.actual_following_Robin_band_unique B T D readD κ hd
  have dp:0<d:=((readD d).mp hd).1
  refine ⟨r,⟨(readR r).mpr ⟨dp.trans hr.1,W⟩,hr⟩,?_⟩
  intro t ht
  exact unique t ⟨ht.2,((readR t).mp ht.1).2⟩

#print axioms ActualHomogeneousJostData.actual_following_Robin_band_unique
#print axioms ActualHomogeneousJostData.actual_following_Robin_count
end AdS4CFT3.Scalar.Thermal.Homogeneous
