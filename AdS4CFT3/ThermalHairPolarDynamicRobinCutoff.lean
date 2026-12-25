import Mathlib

/-!
# Globally regular Robin running counterterm with UV support

The expression (log(r/mu)+kappa)^-1 can have a pole in the
finite-radius exterior. A smooth transition beyond any cut a
with log(r/mu)+kappa>0 for r≥a avoids it. The counterterm is
identically zero near the horizon and agrees exactly with the
physical reciprocal logarithm in the complete UV neighborhood.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Real
open scoped Topology

def robinEll (μ κ r:ℝ):ℝ:=Real.log (r/μ)+κ
def robinTheta (μ κ a r:ℝ):ℝ:=Real.smoothTransition (r-a)/robinEll μ κ r

theorem robinEll_atTop {μ κ:ℝ} (mp:0<μ):Tendsto (robinEll μ κ) atTop atTop:=
  tendsto_atTop_add_const_right atTop κ (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp))

theorem robin_choose_cut {R μ κ:ℝ} (mp:0<μ):
    ∃ a:ℝ,R<a ∧ 0<a ∧ ∀r≥a,0<robinEll μ κ r:=by
  obtain ⟨a,H⟩:=eventually_atTop.mp ((eventually_gt_atTop (max R 0)).and
    ((robinEll_atTop (κ:=κ) mp).eventually (eventually_gt_atTop 0)))
  exact ⟨a,(le_max_left _ _).trans_lt (H a le_rfl).1,
    (le_max_right _ _).trans_lt (H a le_rfl).1,fun r h=>(H r h).2⟩

theorem robinTheta_zero_below {μ κ a r:ℝ} (ra:r≤a):robinTheta μ κ a r=0:=by
  unfold robinTheta
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ra)]
  simp

theorem robinTheta_uv_eq {μ κ a r:ℝ} (ha:a+1≤r):
    robinTheta μ κ a r=(robinEll μ κ r)⁻¹:=by
  unfold robinTheta
  rw [Real.smoothTransition.one_of_one_le (by linarith),one_div]

theorem robinEll_jet {μ κ r:ℝ} (mp:0<μ) (rp:0<r):
    HasDerivAt (robinEll μ κ) (1/r) r:=by
  apply (((Real.hasDerivAt_log (div_pos rp mp).ne').comp r
    ((hasDerivAt_id' r).div_const μ)).add_const κ).congr_deriv
  field_simp [mp.ne',rp.ne']

theorem robinTheta_C1_exterior {R μ κ a:ℝ} (rp:0<R) (mp:0<μ)
    (H:∀r≥a,0<robinEll μ κ r):
    ∀r>R,ContDiffAt ℝ 1 (robinTheta μ κ a) r:=by
  intro r hr
  by_cases ra:r<a
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ra] with t h
    exact robinTheta_zero_below h.le
  · have ell0:robinEll μ κ r≠0:=(H r (le_of_not_gt ra)).ne'
    have h:ContDiffAt ℝ 1 (fun t:ℝ=>t/μ) r:=by fun_prop
    have L:ContDiffAt ℝ 1 (robinEll μ κ) r:=
      ((Real.contDiffAt_log.mpr (div_pos (rp.trans hr) mp).ne').comp r h).add contDiffAt_const
    have A:ContDiffAt ℝ 1 (fun t:ℝ=>Real.smoothTransition (t-a)) r:=
      Real.smoothTransition.contDiffAt.comp r (by fun_prop)
    exact A.div L ell0

theorem robinTheta_uv_jet {R μ κ a r:ℝ} (rp:0<r) (mp:0<μ)
    (H:∀t≥a,0<robinEll μ κ t) (ra:a+1<r):
    HasDerivAt (robinTheta μ κ a) (-(robinTheta μ κ a r)^2/r) r:=by
  have ell0:robinEll μ κ r≠0:=(H r (by linarith)).ne'
  have j:= (robinEll_jet (κ:=κ) mp rp).inv ell0
  have h:HasDerivAt (fun t=>(robinEll μ κ t)⁻¹) (-(robinTheta μ κ a r)^2/r) r:=by
    apply j.congr_deriv
    rw [robinTheta_uv_eq ra.le]
    field_simp [ell0,rp.ne'] <;> ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ra] with t ht
  exact robinTheta_uv_eq ht.le

theorem robinTheta_atTop {μ κ a:ℝ} (mp:0<μ):
    Tendsto (robinTheta μ κ a) atTop (𝓝 0):=by
  apply ((robinEll_atTop (κ:=κ) mp).inv_tendsto_atTop).congr'
  filter_upwards [eventually_ge_atTop (a+1)] with r h
  exact (robinTheta_uv_eq h).symm

#print axioms robin_choose_cut
#print axioms robinTheta_C1_exterior
#print axioms robinTheta_uv_jet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
