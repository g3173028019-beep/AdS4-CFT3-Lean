import AdS4CFT3.ThermalHairHomogeneousCanonicalJostData

/-!
# Common actual small-growth advanced tip normalization

For the single concrete Jost family, on any compact real growth
window n∈[0,1], one genuine nonextremal principal lower bound and
one cap of the actual radial load control the Volterra solution
on a finite slab. The original normalized seed equation and
its bounded flux yield |h(n,r)-1|≤C(r-R), uniformly down to the
tip. Therefore Re(b)=r Re(h)≥R/2 on one actual common tip segment.
This is stronger than pointwise horizon normalization and is
what the static/growing cross-Wronskian gap needs.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex MeasureTheory
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology Interval

def smallGrowthWindow:Set ℂ:=Complex.ofReal '' Icc (0:ℝ) 1

theorem smallGrowthWindow_closed (z:ℂ) (hz:z∈smallGrowthWindow):
    z∈closedLaplace∧‖z‖≤1:=by
  obtain ⟨n,hn,rfl⟩:=hz
  refine ⟨hn.1,?_⟩
  simpa only [Complex.norm_real,Real.norm_of_nonneg hn.1] using hn.2

theorem smallGrowthWindow_real {n:ℝ} (hn:0≤n) (hn1:n≤1):(n:ℂ)∈smallGrowthWindow:=
  ⟨n,⟨hn,hn1⟩,rfl⟩

theorem ActualHomogeneousJostData.common_slab_h_bound
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    {b:ℝ} (rb:P.R<b):
    ∃K L:ℝ,0≤K∧0≤L∧
      (∀z∈smallGrowthWindow,∀r∈Icc P.R b,‖J.h z r‖≤K)∧
      (∀z∈smallGrowthWindow,∀r∈Icc P.R b,‖J.h z r-1‖≤L*(r-P.R)):=by
  obtain ⟨W⟩:=J.background.common_window (Ω:=smallGrowthWindow) rb zero_le_one
    (fun z hz=>smallGrowthWindow_closed z hz)
  let K:=2*‖(1:ℂ)‖*Jost.weight (Jost.damping W.M W.c) P.R b
  have kp:0≤K:=mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (Jost.weight_pos ..).le
  have bound(z:ℂ)(hz:z∈smallGrowthWindow)(r:ℝ)(hr:r∈Icc P.R b):‖J.h z r‖≤K:=by
    have Q:=(Jost.selected_spec J.background 1 (smallGrowthWindow_closed z hz).1).1.slab b rb
    have H:=Jost.solution_cap (W.patches z hz) Q r hr
    exact H.trans (mul_le_mul_of_nonneg_left
      (Jost.weight_mono (W.patches z hz).damping_pos.le P.R hr.2) (by positivity))
  let L:=W.M*K/W.c
  have Lp:0≤L:=div_nonneg (mul_nonneg (by
    have one:(0:ℂ)∈smallGrowthWindow:=by simpa using smallGrowthWindow_real (n:=0) le_rfl zero_le_one
    exact (W.patches 0 one).cap) kp) (by
      have one:(0:ℂ)∈smallGrowthWindow:=by simpa using smallGrowthWindow_real (n:=0) le_rfl zero_le_one
      exact (W.patches 0 one).lower.le)
  refine ⟨K,L,kp,Lp,bound,?_⟩
  intro z hz r hr
  have Q:=(Jost.selected_spec J.background 1 (smallGrowthWindow_closed z hz).1).1.slab b rb
  have q:=Q.equation r hr
  change J.h z r=1+Jost.integral P.R b (Jost.phase z τ)
    (Jost.load z (actualHomogeneousRadialLoad P)) (Jost.principal P.s) (J.h z) r at q
  rw [q,add_sub_cancel_left]
  unfold Jost.integral
  have fluxBound:= (W.patches z hz).flux_bound kp (fun r h=>bound z hz r ⟨h.1.le,h.2⟩)
  have cap:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=P.R) (b:=r)
    (f:=Jost.flux P.R b (Jost.phase z τ) (Jost.load z (actualHomogeneousRadialLoad P))
      (Jost.principal P.s) (J.h z)) (C:=L) (fun t _=>fluxBound t)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hr.1),mul_comm] using cap

#print axioms ActualHomogeneousJostData.common_slab_h_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous
