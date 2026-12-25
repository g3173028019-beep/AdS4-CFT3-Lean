import AdS4CFT3.ThermalHairPolarDynamicActualWeylHighLimit
import AdS4CFT3.ThermalHairPolarDynamicActualWeylInterlacing

/-!
# Exact Robin interlacing at the first and final real growth bands

Every intermediate free interval between two actual
visible Dirichlet poles contains one growing Robin
frequency for every real coupling. The genuine high-
growth Weyl limit now closes the final unbounded
interval too. The first interval starts at the true
static source limit, which determines whether its
additional root is present. These are actual physical
roots, rather than just zeros of an abstract function.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_weyl_unbounded_band_strict_antitone (B:WeylBackground P)
    {a:ℝ} (a0:0≤a) (free:∀r>a,C.dirichletDet (r:ℂ)≠0):
    StrictAntiOn (fun r:ℝ=>(C.response (r:ℂ)).re) (Ioi a):=by
  intro x hx y hy xy
  let b:ℝ:=y+1
  have W:=C.actual_weyl_band B (a:=a) (b:=b) a0 (hy.trans (lt_add_one y)) (fun r hr=>free r hr.1)
  exact W.strict_antitone B ⟨hx,xy.trans (lt_add_one y)⟩ ⟨hy,lt_add_one y⟩ xy

theorem actual_last_visible_dirichlet_band_robin_unique (B:WeylBackground P)
    {a:ℝ} (ap:0<a) (D:C.dirichletDet (a:ℂ)=0) (N:C.scalarNumerator (a:ℂ)≠0)
    (free:∀r>a,C.dirichletDet (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (κ:ℝ):
    ∃!r:ℝ,a<r∧RealRobinMode P κ (r:ℂ):=by
  have left:=(C.nonzero_numerator_forces_visible B ap D N).1
  have right:=C.actual_finite_hair_response_high_tail_atBot B bgQ
  obtain ⟨x,hx,X⟩:=((show ∀ᶠ x:ℝ in 𝓝[>]a,a<x from self_mem_nhdsWithin).and
    (left.eventually (eventually_gt_atTop κ))).exists
  obtain ⟨y,xy,Y⟩:=((eventually_gt_atTop x).and (right.eventually (eventually_lt_atBot κ))).exists
  have yp:=hx.trans xy
  let b:ℝ:=y+1
  let W:=C.actual_weyl_band B (a:=a) (b:=b) ap.le (yp.trans (lt_add_one y)) (fun r hr=>free r hr.1)
  obtain ⟨r,hr,_⟩:=W.robin_exists_between B ⟨hx,xy.trans (lt_add_one y)⟩
    ⟨yp,lt_add_one y⟩ xy X Y
  have rp:=hx.trans hr.1.1
  refine ⟨r,⟨rp,hr.2⟩,?_⟩
  intro t ht
  let b':ℝ:=max r t+1
  have rb:r<b':=(le_max_left r t).trans_lt (lt_add_one _)
  have tb:t<b':=(le_max_right r t).trans_lt (lt_add_one _)
  let band:=C.actual_weyl_band B (a:=a) (b:=b') ap.le (rp.trans rb) (fun r hr=>free r hr.1)
  exact band.robin_unique B ⟨ht.1,tb⟩ ⟨rp,rb⟩ ht.2 hr.2

theorem actual_first_visible_band_robin_threshold (B:WeylBackground P)
    {b χ₀ κ:ℝ} (bp:0<b) (D:C.dirichletDet (b:ℂ)=0) (N:C.scalarNumerator (b:ℂ)≠0)
    (free:∀r∈Ioo 0 b,C.dirichletDet (r:ℂ)≠0)
    (left:Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ₀)):
    (∃!r:ℝ,r∈Ioo 0 b∧RealRobinMode P κ (r:ℂ))↔κ<χ₀:=by
  let band:=C.actual_weyl_band B (a:=0) (b:=b) le_rfl bp free
  have right:=(C.nonzero_numerator_forces_visible B bp D N).2
  constructor
  · rintro ⟨r,⟨rp,W⟩,_⟩
    have val:=(band.robin_iff B rp).mp W
    let t:=r/2
    have tp:0<t:=by dsimp [t];linarith [rp.1]
    have tr:t<r:=by dsimp [t];linarith [rp.1]
    have tb:=tr.trans rp.2
    have T:(C.response (t:ℂ)).re≤χ₀:=by
      apply ge_of_tendsto left
      filter_upwards [Ioo_mem_nhdsGT tp] with x h
      exact (band.strict_antitone B ⟨h.1,h.2.trans tb⟩ ⟨tp,tb⟩ h.2).le
    rw [←val]
    exact ((band.strict_antitone B ⟨tp,tb⟩ rp tr).trans_le T)
  · intro h
    let m:=b/2
    have mp : 0 < m :=by dsimp [m];linarith
    have mb : m < b :=by dsimp [m];linarith
    obtain ⟨x,hx,X⟩:=((show ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),x∈Ioo 0 m from Ioo_mem_nhdsGT mp).and
      (left.eventually (Ioi_mem_nhds h))).exists
    obtain ⟨y,hy,Y⟩:=((show ∀ᶠ y:ℝ in 𝓝[<]b,y∈Ioo m b from Ioo_mem_nhdsLT mb).and
      (right.eventually (eventually_lt_atBot κ))).exists
    have xx:x∈Ioo 0 b:=⟨hx.1,hx.2.trans mb⟩
    have yy:y∈Ioo 0 b:=⟨mp.trans hy.1,hy.2⟩
    obtain ⟨r,hr,_⟩:=band.robin_exists_between B xx yy (hx.2.trans hy.1) X Y
    have rp:r∈Ioo 0 b:=⟨xx.1.trans hr.1.1,hr.1.2.trans yy.2⟩
    exact ⟨r,⟨rp,hr.2⟩,fun t ht=>band.robin_unique B ht.1 rp ht.2 hr.2⟩

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_last_visible_dirichlet_band_robin_unique
#print axioms AnalyticIncomingSource.actual_first_visible_band_robin_threshold
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
