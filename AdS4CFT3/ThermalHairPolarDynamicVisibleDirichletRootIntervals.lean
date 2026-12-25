import AdS4CFT3.ThermalHairPolarDynamicOuterWeylBands
import AdS4CFT3.ThermalHairPolarDynamicDarkRootCount

/-!
# Assign each finite visible Dirichlet root its unique following Robin root

When all positive real Dirichlet determinant zeros are
visible, adjacent intervals and the final unbounded
interval are Dirichlet-free. The actual two-sided Weyl
pole sign and high-real-growth limit then associate
a unique physical Robin root to every Dirichlet root.
The association is injective. This provides the
spectral count from below, complementing the previously
checked sharp dark-corrected upper bound.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

def followingRootBand (D:Finset ℝ) (d r:ℝ):Prop :=
  d<r∧∀e∈D,d<e→r<e

theorem actual_following_visible_dirichlet_band_unique (B:WeylBackground P)
    (D:Finset ℝ) (read:∀r:ℝ,r∈D↔0<r∧C.dirichletDet (r:ℂ)=0)
    (visible:∀r∈D,C.scalarNumerator (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (κ:ℝ) {d:ℝ} (hd:d∈D):
    ∃!r:ℝ,followingRootBand D d r∧RealRobinMode P κ (r:ℂ):=by
  classical
  let F:=D.filter (fun e=>d<e)
  obtain ⟨dp,dd⟩:=(read d).mp hd
  by_cases hn:F.Nonempty
  · let e:=F.min' hn
    have ef:e∈F:=Finset.min'_mem _ _
    obtain ⟨ed,de⟩:=Finset.mem_filter.mp ef
    have min(r:ℝ)(hr:r∈D)(dr:d<r):e≤r:=Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr,dr⟩)
    have free(r:ℝ)(hr:r∈Ioo d e):C.dirichletDet (r:ℂ)≠0:=by
      intro eq
      have rd: r∈D:=(read r).mpr ⟨dp.trans hr.1,eq⟩
      exact hr.2.not_ge (min r rd hr.1)
    obtain ⟨r,⟨re,W⟩,unique⟩:=C.actual_real_Robin_interlacing B dp de dd ((read e).mp ed).2
      (visible d hd) (visible e ed) free κ
    refine ⟨r,⟨⟨re.1,fun b bd dh=>re.2.trans_le (min b bd dh)⟩,W⟩,?_⟩
    intro t ht
    exact unique t ⟨⟨ht.1.1,ht.1.2 e ed de⟩,ht.2⟩
  · have free(r:ℝ)(dr:d<r):C.dirichletDet (r:ℂ)≠0:=by
      intro eq
      exact hn ⟨r,Finset.mem_filter.mpr ⟨(read r).mpr ⟨dp.trans dr,eq⟩,dr⟩⟩
    obtain ⟨r,⟨dr,W⟩,unique⟩:=C.actual_last_visible_dirichlet_band_robin_unique B dp dd (visible d hd) free bgQ κ
    refine ⟨r,⟨⟨dr,?_⟩,W⟩,?_⟩
    · intro e ed de
      exact (hn ⟨e,Finset.mem_filter.mpr ⟨ed,de⟩⟩).elim
    · intro t ht
      exact unique t ⟨ht.1.1,ht.2⟩

theorem following_bands_disjoint {D:Finset ℝ} {d e r:ℝ}
    (hd:d∈D) (he:e∈D) (a:followingRootBand D d r) (b:followingRootBand D e r):d=e:=by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact (a.2 e he h).not_ge b.1.le
  · exact (b.2 d hd h).not_ge a.1.le

theorem actual_visible_dirichlet_robin_count_lower (B:WeylBackground P)
    (D R:Finset ℝ)
    (readD:∀r:ℝ,r∈D↔0<r∧C.dirichletDet (r:ℂ)=0)
    (readR:∀r:ℝ,r∈R↔0<r∧RealRobinMode P κ (r:ℂ))
    (visible:∀r∈D,C.scalarNumerator (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    D.card≤R.card:=by
  classical
  have ex(d:↥D):∃r:ℝ,followingRootBand D d r∧RealRobinMode P κ (r:ℂ):=
    (C.actual_following_visible_dirichlet_band_unique B D readD visible bgQ κ d.property).exists
  let f:↥D→↥R:=fun d=>⟨(ex d).choose,(readR _).mpr
    ⟨((readD d).mp d.property).1.trans (ex d).choose_spec.1.1,(ex d).choose_spec.2⟩⟩
  have inj:Function.Injective f:=by
    intro d e eq
    apply Subtype.ext
    have h:((f d):ℝ)=(f e:ℝ):=congrArg Subtype.val eq
    have D0:followingRootBand D d (f d:ℝ):=(ex d).choose_spec.1
    have E0:followingRootBand D e (f d:ℝ):=h.symm ▸ (ex e).choose_spec.1
    exact following_bands_disjoint d.property e.property D0 E0
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_visible_dirichlet_robin_count_lower
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
