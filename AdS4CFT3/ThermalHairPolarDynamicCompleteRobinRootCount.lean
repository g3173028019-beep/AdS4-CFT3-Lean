import AdS4CFT3.ThermalHairPolarDynamicDarkRootCount
import AdS4CFT3.ThermalHairPolarDynamicActualStaticSpectrumBound

/-!
# Complete real growth root counting when static source extension is genuine

If the actual Dirichlet and real Robin characteristic
determinants possess local holomorphic extensions at
the static threshold, their full positive real spectra
are finite. Their union has a positive minimum if
nonempty, reducing the all-positive count to the
already verified away-from-zero estimate. This bounds
the number of actual growing Robin frequencies by the
number of genuine Dirichlet roots and shared dark
frequencies, not by an assumed pole multiplicity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
open Classical

theorem actual_robin_refined_count_all_positive_finsets {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) (κ:ℝ) (D R:Finset ℝ)
    (dread:∀r,r∈D↔0<r∧C.dirichletDet (r:ℂ)=0)
    (rread:∀r,r∈R↔0<r∧RealRobinMode P κ (r:ℂ)):
    R.card≤D.card+(D.filter (fun r:ℝ=>C.scalarNumerator (r:ℂ)=0)).card+1:=by
  classical
  by_cases h:(D∪R).Nonempty
  · let ε:ℝ:=(D∪R).min' h
    have em:ε∈D∪R:=Finset.min'_mem _ _
    have ep:0<ε:=by
      rcases Finset.mem_union.mp em with d|r
      · exact ((dread ε).mp d).1
      · exact ((rread ε).mp r).1
    have dr(r:ℝ):r∈D↔ε≤r∧C.dirichletDet (r:ℂ)=0:=by
      constructor
      · intro d
        exact ⟨Finset.min'_le _ _ (Finset.mem_union.mpr (Or.inl d)),((dread r).mp d).2⟩
      · intro h
        exact (dread r).mpr ⟨ep.trans_le h.1,h.2⟩
    have rr(r:ℝ):r∈R↔ε≤r∧RealRobinMode P κ (r:ℂ):=by
      constructor
      · intro d
        exact ⟨Finset.min'_le _ _ (Finset.mem_union.mpr (Or.inr d)),((rread r).mp d).2⟩
      · intro h
        exact (rread r).mpr ⟨ep.trans_le h.1,h.2⟩
    exact actual_robin_refined_count_from_dark_roots C B κ ep D R dr rr
  · have e:R=∅:=by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro n
      exact h (n.mono Finset.subset_union_right)
    rw [e,Finset.card_empty]
    omega

theorem actual_robin_refined_count_all_positive {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) (κ:ℝ)
    {dext rext:ℂ→ℂ} (DA:AnalyticAt ℂ dext 0) (RA:AnalyticAt ℂ rext 0)
    (Dg:∀ᶠ z:ℂ in 𝓝 0,0<z.re→C.dirichletDet z=dext z)
    (Rg:∀ᶠ z:ℂ in 𝓝 0,0<z.re→C.robinDet κ z=rext z)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4))
      atTop (𝓝 0)):
    ∃D R:Finset ℝ,(∀r,r∈D↔0<r∧C.dirichletDet (r:ℂ)=0)∧
      (∀r,r∈R↔0<r∧RealRobinMode P κ (r:ℂ))∧
      R.card≤D.card+(D.filter (fun r:ℝ=>C.scalarNumerator (r:ℂ)=0)).card+1:=by
  classical
  let d:=C.dirichlet_finite_with_true_static_extension B DA Dg
  let r:=C.robin_finite_with_true_static_extension B κ RA Rg bgQ
  have dr:∀x,x∈d.toFinset↔0<x∧C.dirichletDet (x:ℂ)=0:=fun _=>d.mem_toFinset
  have rr:∀x,x∈r.toFinset↔0<x∧RealRobinMode P κ (x:ℂ):=fun _=>r.mem_toFinset
  exact ⟨d.toFinset,r.toFinset,dr,rr,actual_robin_refined_count_all_positive_finsets C B κ _ _ dr rr⟩

#print axioms actual_robin_refined_count_all_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
