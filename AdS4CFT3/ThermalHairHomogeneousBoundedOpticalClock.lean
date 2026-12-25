import AdS4CFT3.ThermalHairHomogeneousCanonicalJostData

/-!
# The actual optical clock is bounded above at the AdS boundary

Nonextremality gives the log-divergent negative horizon clock,
while the actual asymptotic speed S/r²→1 yields S≥r²/2
on a common tail. Thus tau+2/r is decreasing on that tail,
and tau itself is increasing on the exterior. Every finite
exterior segment and the entire asymptotic tail have a common
upper clock bound. This is the true geometric input for the
static/growing cross-Wronskian tail estimate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem actual_optical_clock_upper_bound {P:PhysicalWeylProblem}
    (B:WeylBackground P) {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ):
    ∃T:ℝ,∀r>P.R,τ r≤T:=by
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have low:∀ᶠ r in atTop,(1/2:ℝ)<P.s r/r^2:=
    S.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))
  obtain ⟨a,A⟩:=eventually_atTop.mp (low.and (eventually_gt_atTop (max P.R 1)))
  have ap:max P.R 1<a:=(A a le_rfl).2
  have a0:0<a:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
  let f:=fun r:ℝ=>τ r+2/r
  have Jf(r:ℝ)(hr:a≤r):HasDerivAt f ((P.s r)⁻¹-2/r^2) r:=by
    have rp:=a0.trans_le hr
    have d:HasDerivAt (fun t:ℝ=>2/t) (-2/r^2) r:=by
      apply ((hasDerivAt_const r (2:ℝ)).div (hasDerivAt_id' r) rp.ne').congr_deriv
      ring
    apply ((J.background.clock r (ar.trans_le hr)).add d).congr_deriv
    ring
  have anti:AntitoneOn f (Ici a):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a) (fun r hr=>(Jf r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (Jf r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(Jf r hr.le).deriv]
      have rp:=a0.trans hr
      have sp:=J.background.positive r (ar.trans hr)
      have L:= (lt_div_iff₀ (sq_pos_of_pos rp)).mp (A r hr.le).1
      rw [sub_nonpos]
      rw [←one_div]
      apply (div_le_iff₀ sp).mpr
      have h:1≤2*P.s r/r^2:=(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith)
      convert h using 1 <;> ring
  refine ⟨τ a+2/a,?_⟩
  intro r hr
  rcases le_total r a with h|h
  · exact (J.background.clock_mono hr ar h).trans (le_add_of_nonneg_right (div_nonneg (by norm_num) a0.le))
  · have e:=anti (mem_Ici.mpr le_rfl) h h
    have r0:=a0.trans_le h
    exact (le_add_of_nonneg_right (div_nonneg (by norm_num : (0:ℝ)≤2) r0.le)).trans e

theorem actual_optical_clock_positive_increment_cap {P:PhysicalWeylProblem}
    (B:WeylBackground P) {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ):
    ∀a>P.R,∃Δ:ℝ,0≤Δ∧∀r≥a,τ r-τ a≤Δ:=by
  obtain ⟨T,H⟩:=actual_optical_clock_upper_bound B J
  intro a ha
  exact ⟨T-τ a,sub_nonneg.mpr (H a ha),fun r hr=>sub_le_sub_right (H r (ha.trans_le hr)) _⟩

#print axioms actual_optical_clock_upper_bound
#print axioms actual_optical_clock_positive_increment_cap
end AdS4CFT3.Scalar.Thermal.Homogeneous
