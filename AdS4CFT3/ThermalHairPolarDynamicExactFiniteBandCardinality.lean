import AdS4CFT3.ThermalHairPolarDynamicFiniteOrderedGrowthBands
import Mathlib.Data.Fintype.Card

/-!
# Exact cardinality of active physical real growth bands

The finite ordered band decomposition constructs a bijection
between non-Dirichlet Robin exponents and active free gaps,
with independent shared dark roots counted separately.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set

/-- Exact finite count, valid for arbitrary active-band selection,
including an initial static band and an unbounded last band. -/
theorem growth_band_exact_count (D R:Finset ℝ)
    (Dpos : ∀ d : ℝ, d ∈ D → 0 < d) (Rpos : ∀ r : ℝ, r ∈ R → 0 < r)
    {active:ℝ→Prop} [DecidablePred active]
    (exist : ∀ a : ℝ, a ∈ insert 0 D → (active a ↔ ∃ r : ℝ, r ∈ R ∧ growthBandAfter D a r))
    (unique : ∀ a : ℝ, a ∈ insert 0 D → ∀ r : ℝ, r ∈ R → ∀ s : ℝ, s ∈ R →
      growthBandAfter D a r → growthBandAfter D a s → r = s) :
    R.card=(R∩D).card+((insert 0 D).filter active).card:=by
  classical
  let A:=(insert 0 D).filter active
  let F:=R\D
  have ex(a:↥A):∃r:ℝ,r∈R∧growthBandAfter D a r:=
    (exist a ((Finset.mem_filter.mp a.property).1)).mp (Finset.mem_filter.mp a.property).2
  let f:↥A→↥F:=fun a=>⟨(ex a).choose,Finset.mem_sdiff.mpr
    ⟨(ex a).choose_spec.1,growth_band_avoids_D (ex a).choose_spec.2⟩⟩
  have inj:Function.Injective f:=by
    intro a b e
    apply Subtype.ext
    have eq:((f a):ℝ)=((f b):ℝ):=congrArg Subtype.val e
    have h:growthBandAfter D (a:ℝ) (f a:ℝ):=(ex a).choose_spec.2
    have k:growthBandAfter D (b:ℝ) (f b:ℝ):=(ex b).choose_spec.2
    exact growth_band_disjoint (Finset.mem_filter.mp a.property).1
      (Finset.mem_filter.mp b.property).1 Dpos h (eq.symm ▸ k)
  have surj:Function.Surjective f:=by
    intro r
    obtain ⟨rr,rd⟩:=Finset.mem_sdiff.mp r.property
    obtain ⟨a,ha,band⟩:=growth_band_has_predecessor (Rpos r rr) rd
    have ac:active a:=(exist a ha).mpr ⟨r,rr,band⟩
    let a':↥A:=⟨a,Finset.mem_filter.mpr ⟨ha,ac⟩⟩
    refine ⟨a',Subtype.ext ?_⟩
    exact unique a ha _ (ex a').choose_spec.1 _ rr (ex a').choose_spec.2 band
  have eq:=Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  have count:A.card=F.card:=by simpa only [Fintype.card_coe] using eq
  have card:=Finset.card_sdiff_add_card_inter R D
  change F.card+(R∩D).card=R.card at card
  change R.card=(R∩D).card+A.card
  rw [←card,←count,add_comm]

#print axioms growth_band_exact_count
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
