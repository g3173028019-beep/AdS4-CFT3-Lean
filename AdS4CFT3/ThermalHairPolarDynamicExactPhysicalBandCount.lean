import AdS4CFT3.ThermalHairPolarDynamicExactFiniteBandCardinality
import AdS4CFT3.ThermalHairPolarDynamicDarkRootCount
import AdS4CFT3.ThermalHairPolarDynamicOuterWeylBands

/-!
# Exact low-harmonic real growth counting with arbitrary visible and dark roots

In each of the finite Dirichlet-free gaps, the physical
unit-source response is continuous and strictly decreasing.
A real Robin coupling lies in the gap's response range iff
there are two free physical frequencies in the same gap
with values that strictly bracket that coupling. This
criterion covers all endpoint behavior (finite or divergent,
static or dark), and every active gap contributes precisely
one physical growing exponent. A Dirichlet root itself
contributes one iff its scalar numerator vanishes. Thus the
full distinct-frequency count is exact even if the true
Dirichlet determinant has removable scalar singularities.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology Classical
namespace AnalyticIncomingSource

variable {P:PhysicalWeylProblem} (A:AnalyticIncomingSource P)

def activeGrowthBand (D:Finset ℝ) (κ a:ℝ):Prop:=
  ∃x y:ℝ,growthBandAfter D a x∧growthBandAfter D a y∧
    κ<(A.response (x:ℂ)).re∧(A.response (y:ℂ)).re<κ

theorem actual_growth_band_free_interval (B:WeylBackground P)
    (D:Finset ℝ) (readD:∀r:ℝ,r∈D↔0<r∧A.dirichletDet (r:ℂ)=0)
    {a r:ℝ} (ha:a∈insert 0 D) (hr:growthBandAfter D a r):
    ∃c:ℝ,r<c∧growthBandAfter D a c∧PhysicalWeylBand P a c A.response:=by
  have a0:0≤a:=by
    rcases Finset.mem_insert.mp ha with e|e
    · rw [e]
    · exact ((readD _).mp e).1.le
  obtain ⟨c,rc,hc⟩:=growth_band_extension hr
  refine ⟨c,rc,hc,A.actual_weyl_band B a0 hc.1 ?_⟩
  intro x hx eq
  have hxBand:=growth_band_interpolate hc hx.1 hx.2.le
  have inD: x∈D:=(readD x).mpr ⟨a0.trans_lt hx.1,eq⟩
  exact growth_band_avoids_D hxBand inD

theorem actual_following_band_monotone (B:WeylBackground P)
    (D:Finset ℝ) (readD:∀r:ℝ,r∈D↔0<r∧A.dirichletDet (r:ℂ)=0)
    {a x y:ℝ} (ha:a∈insert 0 D)
    (hx:growthBandAfter D a x) (hy:growthBandAfter D a y) (xy:x<y):
    (A.response (y:ℂ)).re<(A.response (x:ℂ)).re:=by
  obtain ⟨c,yc,hc,W⟩:=A.actual_growth_band_free_interval B D readD ha hy
  exact W.strict_antitone B ⟨hx.1,xy.trans yc⟩ ⟨hy.1,yc⟩ xy

theorem actual_following_band_active_iff (B:WeylBackground P)
    (D:Finset ℝ) (readD:∀r:ℝ,r∈D↔0<r∧A.dirichletDet (r:ℂ)=0)
    {κ a:ℝ} (ha:a∈insert 0 D):
    A.activeGrowthBand D κ a↔∃r:ℝ,growthBandAfter D a r∧RealRobinMode P κ (r:ℂ):=by
  constructor
  · rintro ⟨x,y,hx,hy,X,Y⟩
    have xy:x<y:=by
      by_contra! yx
      rcases lt_or_eq_of_le yx with lt|eq
      · exact (Y.trans X).not_ge (A.actual_following_band_monotone B D readD ha hy hx lt).le
      · rw [eq] at Y
        exact X.not_ge Y.le
    obtain ⟨c,yc,hc,W⟩:=A.actual_growth_band_free_interval B D readD ha hy
    obtain ⟨r,⟨rg,mode⟩,_⟩:=W.robin_exists_between B ⟨hx.1,xy.trans yc⟩ ⟨hy.1,yc⟩ xy X Y
    exact ⟨r,growth_band_interpolate hy (hx.1.trans rg.1) rg.2.le,mode⟩
  · rintro ⟨r,hr,mode⟩
    obtain ⟨c,rc,hc,W⟩:=A.actual_growth_band_free_interval B D readD ha hr
    let x:ℝ:=(a+r)/2
    have ax:a<x:=by dsimp [x];linarith [hr.1]
    have xr:x<r:=by dsimp [x];linarith [hr.1]
    have hx:=growth_band_interpolate hr ax xr.le
    have value:=(W.robin_iff B (κ:=κ) (r:=r) ⟨hr.1,rc⟩).mp mode
    refine ⟨x,c,hx,hc,?_ ,?_⟩
    · rw [←value]
      exact A.actual_following_band_monotone B D readD ha hx hr xr
    · rw [←value]
      exact A.actual_following_band_monotone B D readD ha hr hc rc

theorem actual_following_band_robin_unique (B:WeylBackground P)
    (D:Finset ℝ) (readD:∀r:ℝ,r∈D↔0<r∧A.dirichletDet (r:ℂ)=0)
    {κ a r s:ℝ} (ha:a∈insert 0 D)
    (hr:growthBandAfter D a r) (hs:growthBandAfter D a s)
    (R:RealRobinMode P κ (r:ℂ)) (S:RealRobinMode P κ (s:ℂ)):r=s:=by
  have hmax:growthBandAfter D a (max r s):=by
    rcases le_total r s with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨c,mc,hc,W⟩:=A.actual_growth_band_free_interval B D readD ha hmax
  exact W.robin_unique B ⟨hr.1,(le_max_left r s).trans_lt mc⟩ ⟨hs.1,(le_max_right r s).trans_lt mc⟩ R S

theorem actual_exact_growth_frequency_count (B:WeylBackground P)
    (D R:Finset ℝ) (κ:ℝ)
    (readD:∀r:ℝ,r∈D↔0<r∧A.dirichletDet (r:ℂ)=0)
    (readR:∀r:ℝ,r∈R↔0<r∧RealRobinMode P κ (r:ℂ)):
    R.card=(D.filter (fun r:ℝ=>A.scalarNumerator (r:ℂ)=0)).card+
      ((insert 0 D).filter (A.activeGrowthBand D κ)).card:=by
  classical
  have Dpos:∀r∈D,0<r:=fun r h=>((readD r).mp h).1
  have Rpos:∀r∈R,0<r:=fun r h=>((readR r).mp h).1
  have Ex(a:ℝ)(ha:a∈insert 0 D):
      A.activeGrowthBand D κ a↔∃r∈R,growthBandAfter D a r:=by
    rw [A.actual_following_band_active_iff B D readD ha]
    constructor
    · rintro ⟨r,hr,mode⟩
      exact ⟨r,(readR r).mpr ⟨growth_band_label_positive ha Dpos hr,mode⟩,hr⟩
    · rintro ⟨r,rm,hr⟩
      exact ⟨r,hr,((readR r).mp rm).2⟩
  have uniq(a:ℝ)(ha:a∈insert 0 D)(r:ℝ)(rr:r∈R)(s:ℝ)(ss:s∈R)
      (hr:growthBandAfter D a r)(hs:growthBandAfter D a s):r=s:=
    A.actual_following_band_robin_unique B D readD ha hr hs ((readR r).mp rr).2 ((readR s).mp ss).2
  have eq:=growth_band_exact_count D R Dpos Rpos Ex uniq
  have dark:R∩D=D.filter (fun r:ℝ=>A.scalarNumerator (r:ℂ)=0):=by
    apply Finset.ext
    intro r
    rw [Finset.mem_inter,Finset.mem_filter]
    constructor
    · rintro ⟨rr,rd⟩
      obtain ⟨rp,D0⟩:=(readD r).mp rd
      exact ⟨rd,(A.robin_at_dirichlet_frequency_iff_numerator_zero B rp D0 κ).mp ((readR r).mp rr).2⟩
    · rintro ⟨rd,N0⟩
      obtain ⟨rp,D0⟩:=(readD r).mp rd
      exact ⟨(readR r).mpr ⟨rp,(A.robin_at_dirichlet_frequency_iff_numerator_zero B rp D0 κ).mpr N0⟩,rd⟩
  rwa [dark] at eq

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_exact_growth_frequency_count
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
