import AdS4CFT3.ThermalHairPolarDynamicRobinDirichletSeparation

/-!
# Quantitative count of actual real Robin roots from the Dirichlet spectrum

Every two distinct ordinary real Robin frequencies with
invertible metric/log source matrix have a genuine
intervening Dirichlet zero. For a finite Dirichlet
spectrum, assign each such ordinary Robin frequency
the rank of the Dirichlet roots strictly to its left.
This is an injection into a finite set of size N_D+1.
At most N_D further distinct Robin frequencies can
coincide with Dirichlet roots. Thus N_R≤2 N_D+1,
without assuming visibility or simple Dirichlet poles.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set

theorem separated_real_finset_card_bound (D E:Finset ℝ)
    (sep:∀x∈E,∀y∈E,x<y→∃d∈D,x<d∧d<y):
    E.card≤D.card+1:=by
  classical
  let rank:=fun x:ℝ=>(D.filter (fun d=>d<x)).card
  have bound(x:ℝ):rank x<D.card+1:=Nat.lt_succ_of_le (Finset.card_filter_le D (fun d=>d<x))
  let f:E→Fin (D.card+1):=fun x=>⟨rank x,bound x⟩
  have strict(x y:ℝ)(hx:x∈E)(hy:y∈E)(h:x<y):rank x<rank y:=by
    obtain ⟨d,hd,xd,dy⟩:=sep x hx y hy h
    have le:D.filter (fun a=>a<x)⊆D.filter (fun a=>a<y):=by
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1,ha.2.trans h⟩
    have subset:D.filter (fun a=>a<x)⊂D.filter (fun a=>a<y):=
      (Finset.ssubset_iff_of_subset le).mpr
        ⟨d,Finset.mem_filter.mpr ⟨hd,dy⟩,fun hh=>(not_lt_of_ge xd.le) (Finset.mem_filter.mp hh).2⟩
    exact Finset.card_lt_card subset
  have inj:Function.Injective f:=by
    intro x y h
    have e:rank x=rank y:=congrArg Fin.val h
    apply Subtype.ext
    by_contra! n
    rcases lt_or_gt_of_ne n with H|H
    · exact (strict x y x.2 y.2 H).ne e
    · exact (strict y x y.2 x.2 H).ne e.symm
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem actual_robin_count_from_dirichlet_finsets {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) (κ:ℝ) {ε:ℝ} (ep:0<ε)
    (D R:Finset ℝ)
    (dread:∀r,r∈D↔ε≤r∧C.dirichletDet (r:ℂ)=0)
    (rread:∀r,r∈R↔ε≤r∧RealRobinMode P κ (r:ℂ)):
    R.card≤2*D.card+1:=by
  classical
  let F:=R\D
  have sep:∀x∈F,∀y∈F,x<y→∃d∈D,x<d∧d<y:=by
    intro x hx y hy xy
    obtain ⟨hxR,hxD⟩:=Finset.mem_sdiff.mp hx
    obtain ⟨hyR,hyD⟩:=Finset.mem_sdiff.mp hy
    obtain ⟨ex,X⟩:=(rread x).mp hxR
    obtain ⟨ey,Y⟩:=(rread y).mp hyR
    have Dx:C.dirichletDet (x:ℂ)≠0:=fun e=>hxD ((dread x).mpr ⟨ex,e⟩)
    have Dy:C.dirichletDet (y:ℂ)≠0:=fun e=>hyD ((dread y).mpr ⟨ey,e⟩)
    obtain ⟨a,h,eq⟩:=C.actual_robin_roots_separated_by_dirichlet B (ep.trans_le ex) xy Dx Dy X Y
    exact ⟨a,(dread a).mpr ⟨ex.trans h.1.le,eq⟩,h⟩
  have hF:=separated_real_finset_card_bound D F sep
  have hI:(R∩D).card≤D.card:=Finset.card_le_card Finset.inter_subset_right
  have hEq:F.card+(R∩D).card=R.card:=Finset.card_sdiff_add_card_inter R D
  omega

/-- The actual finite real spectrum above any strictly positive
threshold has the corresponding quantitative bound. -/
theorem actual_robin_count_away_zero {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) (κ:ℝ) {ε:ℝ} (ep:0<ε)
    (bgQ:Filter.Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4))
      Filter.atTop (nhds 0)):
    ∃D R:Finset ℝ,(∀r,r∈D↔ε≤r∧C.dirichletDet (r:ℂ)=0)∧
      (∀r,r∈R↔ε≤r∧RealRobinMode P κ (r:ℂ))∧R.card≤2*D.card+1:=by
  classical
  let d:=C.real_dirichlet_roots_finite B ep
  let r:=C.real_robin_modes_finite B κ ep bgQ
  have dr:∀x,x∈d.toFinset↔ε≤x∧C.dirichletDet (x:ℂ)=0:=fun x=>d.mem_toFinset
  have rr:∀x,x∈r.toFinset↔ε≤x∧RealRobinMode P κ (x:ℂ):=fun x=>r.mem_toFinset
  exact ⟨d.toFinset,r.toFinset,dr,rr,actual_robin_count_from_dirichlet_finsets C B κ ep _ _ dr rr⟩

#print axioms actual_robin_count_away_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
