import AdS4CFT3.ThermalHairPolarDynamicVisibleDirichletRootIntervals

/-!
# Exact cardinality of the finite real Robin spectrum when all Dirichlet roots are visible

Every visible Dirichlet root labels a unique Robin root
in its following free band, and the bands are disjoint.
Conversely every Robin root above the first Dirichlet
root belongs to exactly one such band, determined by
the largest strictly smaller Dirichlet root. The first
interval contributes one extra root precisely below its
finite static critical coupling. This counts actual
growth frequencies, not a formal algebraic pole count.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_visible_dirichlet_robin_disjoint (B:WeylBackground P)
    {κ:ℝ} {D R:Finset ℝ}
    (readD:∀r:ℝ,r∈D↔0<r∧C.dirichletDet (r:ℂ)=0)
    (readR:∀r:ℝ,r∈R↔0<r∧RealRobinMode P κ (r:ℂ))
    (visible:∀r∈D,C.scalarNumerator (r:ℂ)≠0):
    Disjoint D R:=by
  apply Finset.disjoint_left.mpr
  intro r hd hr
  obtain ⟨rp,W⟩:=(readR r).mp hr
  exact visible r hd ((C.robin_at_dirichlet_frequency_iff_numerator_zero B rp ((readD r).mp hd).2 κ).mp W)

theorem actual_visible_following_bands_partition_high (B:WeylBackground P)
    {κ:ℝ} (D R:Finset ℝ)
    (readD:∀r:ℝ,r∈D↔0<r∧C.dirichletDet (r:ℂ)=0)
    (readR:∀r:ℝ,r∈R↔0<r∧RealRobinMode P κ (r:ℂ))
    (visible:∀r∈D,C.scalarNumerator (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (hne:D.Nonempty):
    (R.filter (fun r=>D.min' hne<r)).card=D.card:=by
  classical
  let d₀:=D.min' hne
  let F:=R.filter (fun r=>d₀<r)
  have disj:=C.actual_visible_dirichlet_robin_disjoint B readD readR visible
  have rootEx(d:↥D):∃r:ℝ,followingRootBand D d r∧RealRobinMode P κ (r:ℂ):=
    (C.actual_following_visible_dirichlet_band_unique B D readD visible bgQ κ d.property).exists
  let next:↥D→↥F:=fun d=>⟨(rootEx d).choose,Finset.mem_filter.mpr
    ⟨(readR _).mpr ⟨((readD d).mp d.property).1.trans (rootEx d).choose_spec.1.1,(rootEx d).choose_spec.2⟩,
      (Finset.min'_le D d d.property).trans_lt (rootEx d).choose_spec.1.1⟩⟩
  have predEx(r:↥F):∃d:↥D,followingRootBand D d r:=by
    obtain ⟨rR,dr⟩:=Finset.mem_filter.mp r.property
    let A:=D.filter (fun d:ℝ=>d<r)
    have ne:A.Nonempty:=⟨d₀,Finset.mem_filter.mpr ⟨Finset.min'_mem D hne,dr⟩⟩
    let d:=A.max' ne
    have dm:d∈A:=Finset.max'_mem A ne
    obtain ⟨hd,dr'⟩:=Finset.mem_filter.mp dm
    refine ⟨⟨d,hd⟩,dr',?_⟩
    intro e he de
    by_contra! ere
    have ne:r.val≠e:=fun h=>Finset.disjoint_left.mp disj he (by rwa [←h])
    have er:e<r:=lt_of_le_of_ne ere ne.symm
    have em:e∈A:=Finset.mem_filter.mpr ⟨he,er⟩
    exact de.not_ge (Finset.le_max' A e em)
  have nextInj:Function.Injective next:=by
    intro d e h
    apply Subtype.ext
    exact following_bands_disjoint d.property e.property (rootEx d).choose_spec.1
      ((congrArg Subtype.val h).symm ▸ (rootEx e).choose_spec.1)
  have nextSurj:Function.Surjective next:=by
    intro r
    obtain ⟨d,dr⟩:=predEx r
    obtain ⟨rR,_⟩:=Finset.mem_filter.mp r.property
    obtain ⟨x,hx,uniq⟩:=C.actual_following_visible_dirichlet_band_unique B D readD visible bgQ κ d.property
    have e₁:((next d):ℝ)=x:=uniq (next d) (rootEx d).choose_spec
    have e₂:(r:ℝ)=x:=uniq r ⟨dr,((readR r).mp rR).2⟩
    exact ⟨d,Subtype.ext (e₁.trans e₂.symm)⟩
  have card:=Fintype.card_congr (Equiv.ofBijective next ⟨nextInj,nextSurj⟩)
  simpa only [F,Fintype.card_coe] using card.symm

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_visible_following_bands_partition_high
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
