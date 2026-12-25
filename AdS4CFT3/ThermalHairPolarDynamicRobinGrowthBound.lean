import AdS4CFT3.ThermalHairPolarDynamicRobinGlobalPotential
import AdS4CFT3.ThermalHairPolarDynamicRunningRobinShift
import AdS4CFT3.ThermalHairPolarDynamicGrowthOriginalEnds

/-!
# Real Robin finite-hair uniform high-growth exclusion

A cutoff a exists to the right of every inverse-log pole.
The corrected real Robin potential has a finite spectral
lower bound independent of the growth exponent. The running
shift is differentiated exactly in the whole exterior and
does not alter the actual ingoing energy near the horizon.
With the genuine real Robin energy zero at infinity this
excludes every mode with z²>C. It is not a sign or stability
claim for the smaller real eigenvalues.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem actual_cutoff_theta_derivative {R μ κ a r:ℝ}
    (rp:0<R) (mp:0<μ) (cut:∀t≥a,0<robinEll μ κ t) (hr:R<r):
    HasDerivAt (robinTheta μ κ a) (robinTau μ κ a r/r) r:=by
  have j:=(robinTheta_C1_exterior rp mp cut r hr).differentiableAt (by norm_num)
  apply j.hasDerivAt.congr_deriv
  unfold robinTau
  field_simp [(rp.trans hr).ne']

theorem running_robin_shift_smooth {R g l μ κ a:ℝ} {x:ℝ → Coordinates}
    (H:FiniteHairExterior R g l x) (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    (J:∀r>R,CompactJets (fun t=>fromCoordinates g l (x t)) r):
    ShiftSmooth R (runningRobinShift (fun t=>fromCoordinates g l (x t)) (robinTheta μ κ a)):=by
  let q:ℝ→Data:=fun t=>fromCoordinates g l (x t)
  have fixed (r:ℝ):FixedCouplings q r:=by constructor <;> intro t <;> rfl
  constructor
  · intro r hr
    exact ((compact_aHat_jet (J r hr) (fixed r) (H.chart r hr).ell).fun_div
      (hasDerivAt_id' r) (H.radius.trans hr).ne').differentiableAt
  · intro r hr
    exact ((hasDerivAt_id' r).fun_mul (compact_cHat_jet (J r hr) (fixed r)
      (H.chart r hr).ell)).differentiableAt
  · intro r hr
    have θ:=actual_cutoff_theta_derivative H.radius mp cut hr
    have B:HasDerivAt (fun t=>correctedBhat (q t)) (correctedBhatDot (q r)/r) r:=
      compact_correctedBhat_jet (J r hr) (fixed r) (H.chart r hr).total
    have E:=running_robin_Bhat_jet (J r hr) (fixed r) θ
    exact (((hasDerivAt_id' r).fun_pow 3).fun_mul B |>.fun_add
      (((hasDerivAt_id' r).fun_pow 3).fun_mul E)).differentiableAt

theorem real_robin_ingoing_energy_zero {R g l μ κ a:ℝ} {x:ℝ → Coordinates}
    (H:FiniteHairExterior R g l x) (ra:R<a) {u:ℝ→Canonical}
    (X:Tendsto (fun r=>(u r).x) (𝓝[>]R) (𝓝 0))
    (W:Tendsto (fun r=>(u r).y) (𝓝[>]R) (𝓝 0))
    (P:Tendsto (fun r=>(u r).p) (𝓝[>]R) (𝓝 0))
    (Q:Tendsto (fun r=>(u r).q) (𝓝[>]R) (𝓝 0)):
    Tendsto (fun r=>pairEnergy
      (fullShift (runningRobinShift (fun t=>fromCoordinates g l (x t))
        (robinTheta μ κ a) r) (u r))) (𝓝[>]R) (𝓝 0):=by
  apply (corrected_ingoing_energy_zero H X W P Q).congr'
  filter_upwards [Ioo_mem_nhdsGT ra] with r hr
  unfold runningRobinShift robinPointShift correctedShift pointShift
  rw [robinTheta_zero_below hr.2.le]
  simp [robinBhat]

theorem real_robin_uniform_growth_bound {R g l μ κ:ℝ} {x:ℝ → Coordinates}
    (gp:0<g) (lp:0<l) (H:FiniteHairExterior R g l x)
    (J:∀r>R,CompactJets (fun t=>fromCoordinates g l (x t)) r)
    (mp:0<μ):
    ∃ a C:ℝ,R<a ∧ 0<a ∧ 0≤C ∧ (∀r≥a,0<robinEll μ κ r) ∧
      ∀z:ℝ,C<z^2 → ∀u:ℝ→Canonical,
      PencilPath R (fun r=>compactReference (fromCoordinates g l (x r)) r)
        (fun r=>compactWeight (fromCoordinates g l (x r)) r) ((z^2:ℝ):ℂ) u →
      Tendsto (fun r=>(u r).x) (𝓝[>]R) (𝓝 0) →
      Tendsto (fun r=>(u r).y) (𝓝[>]R) (𝓝 0) →
      Tendsto (fun r=>(u r).p) (𝓝[>]R) (𝓝 0) →
      Tendsto (fun r=>(u r).q) (𝓝[>]R) (𝓝 0) →
      Tendsto (fun r=>pairEnergy (fullShift (runningRobinShift
        (fun t=>fromCoordinates g l (x t)) (robinTheta μ κ a) r) (u r))) atTop (𝓝 0) →
      ∀r>R,(u r).x=0 ∧ (u r).y=0 ∧ (u r).p=0 ∧ (u r).q=0:=by
  obtain ⟨a,ra,ap,cut⟩:=robin_choose_cut (R:=R) (κ:=κ) mp
  let q:ℝ→Data:=fun t=>fromCoordinates g l (x t)
  let A:=fun r=>compactReference (q r) r
  let K:=fun r=>compactWeight (q r) r
  let theta:=robinTheta μ κ a
  let tau:=robinTau μ κ a
  let S:=runningRobinShift q theta
  obtain ⟨C,hc,B⟩:=finite_hair_robin_uniform_potential_bound gp lp H mp ra cut
  have fixed (r:ℝ):FixedCouplings q r:=by constructor <;> intro t <;> rfl
  have Wp (r:ℝ) (hr:R<r):0<(K r).a ∧ 0<(K r).b-(K r).c^2/(K r).a:=by
    obtain ⟨a,b⟩:=compact_weight_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a,?_⟩
    change 0<(compactWeight (q r) r).b-(compactWeight (q r) r).c^2/(compactWeight (q r) r).a
    rw [b]
    have hrho:0≤(q r).rho:=by rw [show (q r).rho=(r⁻¹)^2 from H.rho r hr];positivity
    have hF:0<(q r).F:=H.speed r hr
    have hg:0<(q r).gamma:=gp
    have hl:0<(q r).lam:=lp
    positivity
  have Kp (r:ℝ) (hr:R<r):0<(A r).k11 ∧ 0<(A r).k22-(A r).k12^2/(A r).k11:=by
    obtain ⟨a,b⟩:=compact_kinetic_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a,?_⟩
    change 0<(compactReference (q r) r).k22-(compactReference (q r) r).k12^2/(compactReference (q r) r).k11
    rw [b]
    have hF:0<(q r).F:=H.speed r hr
    have hg:0<(q r).gamma:=gp
    have rr:0<r:=H.radius.trans hr
    positivity
  have L(r:ℝ)(hr:R<r)(X Y:ℂ):
      potentialEnergy (fullShiftBlocks (A r) (S r) (shiftDerivative S r)) X Y≥ -C*weightEnergy (K r) X Y:=by
    have T:=actual_cutoff_theta_derivative H.radius mp cut hr
    have j:=running_robin_shift_jet (J r hr) (fixed r) T (H.radius.trans hr).ne'
      (H.chart r hr).ell (H.chart r hr).total
    change potentialEnergy (fullShiftBlocks (A r) (S r) (shiftDerivative (runningRobinShift q theta) r)) X Y≥_
    rw [j]
    exact B r hr X Y
  refine ⟨a,C,ra,ap,hc,cut,?_⟩
  intro z hz u P xh yh ph qh uv
  exact high_growth_exclusion P hz (running_robin_shift_smooth H mp cut J) Wp Kp L
    (real_robin_ingoing_energy_zero H ra xh yh ph qh) uv

#print axioms real_robin_uniform_growth_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
