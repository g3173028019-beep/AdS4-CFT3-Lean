import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource

/-!
# Exact finite-hair real Robin threshold in the Dirichlet-free growing sector

The physical imaginary flux excludes off-axis growing
frequencies. If the actual finite-hair Dirichlet source
is nonzero on the positive real axis, the true unit
scalar Weyl response strictly decreases on that axis.
A finite static limit χ₀ is therefore an upper
threshold for real Robin growth. Given a lower limiting
response χ∞ at high growth, there is exactly one
actual growing Robin frequency iff χ∞<κ<χ₀. In the
divergent high-tail case χ→−∞ this becomes κ<χ₀.
The hypotheses about the physical static and high-tail
response are explicit, not consequences assumed merely
from holomorphy or a finite growth cutoff.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_positive_axis_weyl_strict_antitone (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0):
    StrictAntiOn (fun r:ℝ=>(C.response (r:ℂ)).re) (Ioi 0):=by
  intro x hx y hy xy
  let b:ℝ:=y+1
  have band:=C.actual_weyl_band B (a:=0) (b:=b) le_rfl (hy.trans (lt_add_one y))
    (fun r hr=>free r hr.1)
  exact (band.strict_antitone B) ⟨hx,xy.trans (lt_add_one y)⟩
    ⟨hy,lt_add_one y⟩ xy

theorem actual_positive_axis_robin_iff (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0) {r κ:ℝ} (rp:0<r):
    RealRobinMode P κ (r:ℂ)↔(C.response (r:ℂ)).re=κ:=by
  have d:=free r rp
  rw [real_robin_mode_iff_weyl B.mupos ((C.dirichlet_free_iff B rp).mpr d)
    (C.response_solved rp d)]
  constructor
  · intro h;rw [h,Complex.ofReal_re]
  · intro h;apply Complex.ext
    · exact h
    · exact C.response_real_on_free_axis B rp d

theorem actual_weyl_upper_static_threshold (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0) {χ₀:ℝ}
    (left:Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ₀))
    {r:ℝ} (rp:0<r):
    (C.response (r:ℂ)).re<χ₀:=by
  let f:=fun r:ℝ=>(C.response (r:ℂ)).re
  have A:=C.actual_positive_axis_weyl_strict_antitone B free
  let m:ℝ:=r/2
  have mp : 0 < m :=by dsimp [m];linarith
  have mr : m < r :=by dsimp [m];linarith
  have bound:f m≤χ₀:=by
    apply ge_of_tendsto left
    filter_upwards [Ioo_mem_nhdsGT mp] with t h
    exact (A h.1 mp h.2).le
  exact (A mp rp mr).trans_le bound

theorem actual_no_robin_growth_at_or_above_static_threshold (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0) {χ₀ κ:ℝ}
    (left:Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ₀))
    (bound:χ₀≤κ):
    ∀z:ℂ,0<z.re→¬RealRobinMode P κ z:=by
  intro z zp W
  have zi:=B.robin_growth_is_real zp W
  have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  rw [←eq] at W
  have v:=(C.actual_positive_axis_robin_iff B free zp).mp W
  have less:=C.actual_weyl_upper_static_threshold B free left zp
  rw [v] at less
  exact (not_lt_of_ge bound) less

theorem actual_single_growing_robin_below_static_threshold (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0) {χ₀ κ:ℝ}
    (left:Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ₀))
    (right:Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) atTop atBot):
    (∃!z:ℂ,0<z.re∧RealRobinMode P κ z)↔κ<χ₀:=by
  constructor
  · rintro ⟨z,⟨zp,W⟩,_⟩
    by_contra! h
    exact C.actual_no_robin_growth_at_or_above_static_threshold B free left h z zp W
  · intro h
    obtain ⟨x,hx,X⟩:=((show ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),0<x from self_mem_nhdsWithin).and
      (left.eventually (Ioi_mem_nhds h))).exists
    obtain ⟨y,xy,Y⟩:=((eventually_gt_atTop x).and (right.eventually (eventually_lt_atBot κ))).exists
    have yp:=hx.trans xy
    let b:ℝ:=y+1
    let W:=C.actual_weyl_band B (a:=0) (b:=b) le_rfl (yp.trans (lt_add_one y)) (fun r hr=>free r hr.1)
    obtain ⟨r,hr,_⟩:=W.robin_exists_between B ⟨hx,xy.trans (lt_add_one y)⟩
      ⟨yp,lt_add_one y⟩ xy X Y
    have rp:=hx.trans hr.1.1
    refine ⟨r,⟨rp,hr.2⟩,?_⟩
    intro z hz
    have zi:=B.robin_growth_is_real hz.1 hz.2
    have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
    have Z:RealRobinMode P κ (z.re:ℂ):=by rw [eq];exact hz.2
    have E: (C.response (z.re:ℂ)).re=(C.response (r:ℂ)).re:=
      ((C.actual_positive_axis_robin_iff B free hz.1).mp Z).trans
        ((C.actual_positive_axis_robin_iff B free rp).mp hr.2).symm
    have anti:=C.actual_positive_axis_weyl_strict_antitone B free
    have equal:z.re=r:=by
      by_contra ne
      rcases lt_or_gt_of_ne ne with e|e
      · exact (anti hz.1 rp e).ne E.symm
      · exact (anti rp hz.1 e).ne E
    rw [←eq,equal]

#print axioms actual_no_robin_growth_at_or_above_static_threshold
#print axioms actual_single_growing_robin_below_static_threshold
end AnalyticIncomingSource
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
