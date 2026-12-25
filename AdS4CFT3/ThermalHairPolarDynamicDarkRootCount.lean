import AdS4CFT3.ThermalHairPolarDynamicRobinRootCount

/-!
# Sharp physical root-count correction for shared dark Dirichlet frequencies

At a true Dirichlet determinant root D=0 the actual
Robin determinant κD−N vanishes iff N=0, independently
of the real coupling. Thus shared Robin/Dirichlet root
positions are exactly the finite set of dark scalar
numerator zeros within the Dirichlet spectrum, even
if their original metric-source row is degenerate.
The ordinary Robin roots are still separated by
Dirichlet roots. Counting them separately improves the
bound to N_R≤N_D+N_dark+1. If all Dirichlet roots
are visible, there are at most N_D+1 Robin exponents.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set

theorem AnalyticIncomingSource.robin_at_dirichlet_frequency_iff_numerator_zero
    {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P) (B:WeylBackground P) {z:ℂ}
    (zp:0<z.re) (D:C.dirichletDet z=0) (κ:ℝ):
    RealRobinMode P κ z↔C.scalarNumerator z=0:=by
  rw [C.robin_mode_iff B zp κ]
  simp [AnalyticIncomingSource.robinDet,D]

theorem actual_shared_robin_dirichlet_roots_exact {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) (κ:ℝ) {ε:ℝ} (ep:0<ε)
    (D R:Finset ℝ)
    (dread:∀r,r∈D↔ε≤r∧C.dirichletDet (r:ℂ)=0)
    (rread:∀r,r∈R↔ε≤r∧RealRobinMode P κ (r:ℂ)):
    R∩D=D.filter (fun r:ℝ=>C.scalarNumerator (r:ℂ)=0):=by
  classical
  apply Finset.ext
  intro r
  rw [Finset.mem_inter,Finset.mem_filter]
  constructor
  · rintro ⟨rr,dd⟩
    obtain ⟨h,W⟩ := (rread r).mp rr
    have D0 := ((dread r).mp dd).2
    exact ⟨dd,(C.robin_at_dirichlet_frequency_iff_numerator_zero B (ep.trans_le h) D0 κ).mp W⟩
  · rintro ⟨dd,N0⟩
    obtain ⟨h,D0⟩ := (dread r).mp dd
    exact ⟨(rread r).mpr ⟨h,(C.robin_at_dirichlet_frequency_iff_numerator_zero B (ep.trans_le h) D0 κ).mpr N0⟩,dd⟩

theorem actual_robin_refined_count_from_dark_roots {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) (κ:ℝ) {ε:ℝ} (ep:0<ε)
    (D R:Finset ℝ)
    (dread:∀r,r∈D↔ε≤r∧C.dirichletDet (r:ℂ)=0)
    (rread:∀r,r∈R↔ε≤r∧RealRobinMode P κ (r:ℂ)):
    R.card≤D.card+(D.filter (fun r:ℝ=>C.scalarNumerator (r:ℂ)=0)).card+1:=by
  classical
  let F:=R\D
  have sep:∀x∈F,∀y∈F,x<y→∃d∈D,x<d∧d<y:=by
    intro x hx y hy xy
    obtain ⟨hxR,hxD⟩:=Finset.mem_sdiff.mp hx
    obtain ⟨hyR,hyD⟩:=Finset.mem_sdiff.mp hy
    obtain ⟨ex,X⟩:=(rread x).mp hxR
    obtain ⟨ey,Y⟩:=(rread y).mp hyR
    have Dx:C.dirichletDet (x:ℂ)≠0:=fun h=>hxD ((dread x).mpr ⟨ex,h⟩)
    have Dy:C.dirichletDet (y:ℂ)≠0:=fun h=>hyD ((dread y).mpr ⟨ey,h⟩)
    obtain ⟨a,h,eq⟩:=C.actual_robin_roots_separated_by_dirichlet B (ep.trans_le ex) xy Dx Dy X Y
    exact ⟨a,(dread a).mpr ⟨ex.trans h.1.le,eq⟩,h⟩
  have fbound:=separated_real_finset_card_bound D F sep
  have E:=Finset.card_sdiff_add_card_inter R D
  rw [actual_shared_robin_dirichlet_roots_exact C B κ ep D R dread rread] at E
  change F.card+(D.filter fun r:ℝ=>C.scalarNumerator (r:ℂ)=0).card=R.card at E
  omega

#print axioms actual_robin_refined_count_from_dark_roots
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
