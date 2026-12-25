import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylBand

/-!
# Exact finite-endpoint Robin threshold on a real Weyl band

If the normalized physical Weyl family has finite one-sided
limits at both ends of a Dirichlet-free real band, the
admissible Robin coupling range is precisely the open interval
between those limits. There is exactly one nontrivial growing
mode frequency for a coupling in that interval, and none
outside. The endpoint limits are separate physical inputs;
no assumption of a static analytic extension is hidden.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem strictAnti_band_limit_bounds {F:ℝ→ℝ} {a b L U:ℝ}
    (M:StrictAntiOn F (Ioo a b))
    (left:Tendsto F (𝓝[>]a) (𝓝 U)) (right:Tendsto F (𝓝[<]b) (𝓝 L))
    {x:ℝ} (hx:x∈Ioo a b):
    L<F x∧F x<U:=by
  let m:ℝ:=(x+b)/2
  let n:ℝ:=(a+x)/2
  have xm:x < m:=by dsimp [m];linarith [hx.2]
  have mb:m<b:=by dsimp [m];linarith [hx.2]
  have an:a<n:=by dsimp [n];linarith [hx.1]
  have nx:n<x:=by dsimp [n];linarith [hx.1]
  have hm:m∈Ioo a b:=⟨hx.1.trans xm,mb⟩
  have hn:n∈Ioo a b:=⟨an,nx.trans hx.2⟩
  have Lo:L≤F m:=by
    apply le_of_tendsto right
    filter_upwards [Ioo_mem_nhdsLT mb] with t ht
    exact (M hm ⟨hm.1.trans ht.1,ht.2⟩ ht.1).le
  have Hi:F n≤U:=by
    apply ge_of_tendsto left
    filter_upwards [Ioo_mem_nhdsGT an] with t ht
    exact (M ⟨ht.1,ht.2.trans hn.2⟩ hn ht.2).le
  exact ⟨Lo.trans_lt (M hx hm xm),(M hn hx nx).trans_le Hi⟩

theorem PhysicalWeylBand.robin_unique_iff_endpoint_range
    {P:PhysicalWeylProblem} {a b L U κ:ℝ} {f:ℂ→ℂ}
    (H:WeylBackground P) (B:PhysicalWeylBand P a b f)
    (left:Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[>]a) (𝓝 U))
    (right:Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[<]b) (𝓝 L)):
    (∃! r:ℝ,r∈Ioo a b∧RealRobinMode P κ (r:ℂ))↔L<κ∧κ<U:=by
  have anti:=B.strict_antitone H
  constructor
  · rintro ⟨r,⟨hr,w⟩,uniq⟩
    have e:=(B.robin_iff H hr).mp w
    simpa only [e] using strictAnti_band_limit_bounds anti left right hr
  · rintro ⟨lo,hi⟩
    let m:ℝ:=(a+b)/2
    have am:a < m:=by dsimp [m];linarith [B.interval]
    have mb:m < b:=by dsimp [m];linarith [B.interval]
    obtain ⟨r,hr,rhi⟩:=((show ∀ᶠ t in 𝓝[>]a,t∈Ioo a m from Ioo_mem_nhdsGT am).and (left.eventually (Ioi_mem_nhds hi))).exists
    obtain ⟨s,hs,slo⟩:=((show ∀ᶠ t in 𝓝[<]b,t∈Ioo m b from Ioo_mem_nhdsLT mb).and (right.eventually (Iio_mem_nhds lo))).exists
    have rr:r∈Ioo a b:=⟨hr.1,hr.2.trans mb⟩
    have ss:s∈Ioo a b:=⟨am.trans hs.1,hs.2⟩
    obtain ⟨t,ht,uniq⟩:=B.robin_exists_between H rr ss (hr.2.trans hs.1) rhi slo
    have T:t∈Ioo a b:=⟨rr.1.trans ht.1.1,ht.1.2.trans ss.2⟩
    refine ⟨t,⟨T,ht.2⟩,?_⟩
    intro y hy
    exact B.robin_unique H hy.1 T hy.2 ht.2

theorem PhysicalWeylBand.no_robin_outside_endpoint_range
    {P:PhysicalWeylProblem} {a b L U κ:ℝ} {f:ℂ→ℂ}
    (H:WeylBackground P) (B:PhysicalWeylBand P a b f)
    (left:Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[>]a) (𝓝 U))
    (right:Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[<]b) (𝓝 L))
    (outside:κ≤L∨U≤κ):∀r∈Ioo a b,¬RealRobinMode P κ (r:ℂ):=by
  intro r hr w
  have e:=(B.robin_iff H hr).mp w
  have range:=strictAnti_band_limit_bounds (B.strict_antitone H) left right hr
  rw [e] at range
  rcases outside with h|h
  · exact (not_lt_of_ge h) range.1
  · exact (not_lt_of_ge h) range.2

/-- Interlacing in a band bounded by visible Dirichlet poles:
the Weyl response is +∞ at the left and −∞ at the right,
so every finite real Robin coupling produces exactly one
growth exponent inside the interval. -/
theorem PhysicalWeylBand.robin_unique_between_divergent_poles
    {P:PhysicalWeylProblem} {a b κ:ℝ} {f:ℂ→ℂ}
    (H:WeylBackground P) (B:PhysicalWeylBand P a b f)
    (left:Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[>]a) atTop)
    (right:Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[<]b) atBot):
    ∃! r:ℝ,r∈Ioo a b∧RealRobinMode P κ (r:ℂ):=by
  let m:ℝ:=(a+b)/2
  have am:a < m:=by dsimp [m];linarith [B.interval]
  have mb:m < b:=by dsimp [m];linarith [B.interval]
  obtain ⟨r,hr,rhi⟩:=((show ∀ᶠ t in 𝓝[>]a,t∈Ioo a m from Ioo_mem_nhdsGT am).and (left.eventually (eventually_gt_atTop κ))).exists
  obtain ⟨s,hs,slo⟩:=((show ∀ᶠ t in 𝓝[<]b,t∈Ioo m b from Ioo_mem_nhdsLT mb).and (right.eventually (eventually_lt_atBot κ))).exists
  have rr:r∈Ioo a b:=⟨hr.1,hr.2.trans mb⟩
  have ss:s∈Ioo a b:=⟨am.trans hs.1,hs.2⟩
  obtain ⟨t,ht,uniq⟩:=B.robin_exists_between H rr ss (hr.2.trans hs.1) rhi slo
  have T:t∈Ioo a b:=⟨rr.1.trans ht.1.1,ht.1.2.trans ss.2⟩
  refine ⟨t,⟨T,ht.2⟩,?_⟩
  intro y hy
  exact B.robin_unique H hy.1 T hy.2 ht.2

#print axioms PhysicalWeylBand.robin_unique_iff_endpoint_range
#print axioms PhysicalWeylBand.robin_unique_between_divergent_poles
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
