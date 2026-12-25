import AdS4CFT3.ThermalHairHomogeneousLegacyJointUVFirstRates
import AdS4CFT3.ThermalHairPolarUVJointFrequencyEnvelope

/-! # Genuine near-bald family supplies the true joint UV operator envelope

The original family physical five first rates control
the exact seven ordinary normalized UV coefficients of
the polynomial longitudinal transport. The scalar force
and mass use the actual quartic potential. Their joint
scaled deviation tends to the same unit radial coordinate
as in the fixed-background calculation, giving a
background-uniform residual M/r on every bounded complex
frequency window.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Window
open scoped Topology

def movingTrueUVGeo (P:ℝ→PhysicalWeylProblem) (φ:QBFArealChart→ℝ) (h:ℝ) (w:ℝ×ℝ):Geo:=
  let r:=movingPhysicalRadius P w
  normalized r ((P w.1).d r) ((P w.1).s r) ((P w.1).Z r) ((P w.1).p r)
    (quarticPrime h (φ (w.1,r))) (quarticHessian h (φ (w.1,r)))

theorem moving_quartic_UV_joint_first_packed
    {P:ℝ→PhysicalWeylProblem} {φ:QBFArealChart→ℝ} {b:ℝ}
    (R:ContinuousAt (fun s=>(P s).R) b)
    (H:MovingQuarticUVFirstRates b P φ) (h:ℝ):
    Tendsto (fun w=>(movingPhysicalRadius P w:ℂ) • (movingTrueUVGeo P φ h w-ads))
      (𝓝 b ×ˢ atTop) (𝓝 unitRadial):=by
  let l:Filter (ℝ×ℝ):=𝓝 b ×ˢ atTop
  let r:=movingPhysicalRadius P
  let f:=fun w:ℝ×ℝ=>φ (w.1,r w)
  have RT:=moving_physical_radius_joint_UV R
  have rp:∀ᶠ w in l,0<r w:=RT.eventually (eventually_gt_atTop 0)
  have I:Tendsto (fun w=>(r w)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp RT
  have f0:Tendsto f l (𝓝 0):=by
    apply (show Tendsto (fun w=>(r w*f w)*(r w)⁻¹) l (𝓝 0) by simpa using H.scalar.mul I).congr'
    filter_upwards [rp] with w rw
    field_simp [rw.ne']
  have force:Tendsto (fun w=>r w*quarticPrime h (f w)) l (𝓝 0):=by
    apply (show Tendsto (fun w=>h*((r w*f w)*(f w)^2)+(-(9/4))*(r w*f w)) l (𝓝 0) by
      simpa using ((H.scalar.mul (f0.pow 2)).const_mul h).add (H.scalar.const_mul (-(9/4):ℝ))).congr'
    exact Eventually.of_forall fun w=>by unfold quarticPrime;ring
  have mass:Tendsto (fun w=>r w*(quarticHessian h (f w)+9/4)) l (𝓝 0):=by
    apply (show Tendsto (fun w=>(3*h)*((r w*f w)*f w)) l (𝓝 0) by
      simpa using (H.scalar.mul f0).const_mul (3*h)).congr'
    exact Eventually.of_forall fun w=>by unfold quarticHessian;ring
  have lift {f:ℝ×ℝ→ℝ} {a:ℝ} (L:Tendsto f l (𝓝 a)):Tendsto (fun w=>(f w:ℂ)) l (𝓝 (a:ℂ)):=
    (Complex.continuous_ofReal.tendsto a).comp L
  apply tendsto_pi_nhds.mpr
  intro i;fin_cases i
  · apply (tendsto_const_nhds (x:=(1:ℂ))).congr'
    filter_upwards [rp] with w rw
    change 1=(r w:ℂ)*((r w:ℂ)⁻¹-0)
    simp [Complex.ofReal_ne_zero.mpr rw.ne']
  · simpa [movingTrueUVGeo,normalized,ads,unitRadial] using lift H.lapse
  · simpa [movingTrueUVGeo,normalized,ads,unitRadial] using lift H.speed
  · simpa [movingTrueUVGeo,normalized,ads,unitRadial] using lift H.redshift
  · apply (lift H.slope).congr'
    exact Eventually.of_forall fun w=>by dsimp [movingTrueUVGeo,normalized,ads,unitRadial,r];push_cast;ring
  · simpa [movingTrueUVGeo,normalized,ads,unitRadial,r,f] using lift force
  · simpa [movingTrueUVGeo,normalized,ads,unitRadial,r,f,sub_neg_eq_add] using lift mass

theorem original_quartic_joint_UV_frequency_coefficient_envelope
    {R δ:ℝ→ℝ} {b γ lam μ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (Rc:ContinuousAt R b)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (T:ℝ):
    let A:=movingLegacyQuartic R γ lam μ h m χ φ
    ∃M:ℝ,0≤M∧∀ᶠ w:ℝ×ℝ in 𝓝 b ×ˢ atTop,∀z:ℂ,‖z‖≤T→∀v:Cell,
      ‖residual (movingTrueUVGeo A φ h w) γ lam z v‖≤(M/movingPhysicalRadius A w)*‖v‖:=by
  dsimp only
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  let q:=movingTrueUVGeo A φ h
  let r:=movingPhysicalRadius A
  let L:Filter (ℝ×ℝ):=𝓝 b ×ˢ atTop
  let K:=‖unitRadial‖+1
  have kp:0≤K:=by positivity
  have F:=original_quartic_moving_UV_first_rates (lam:=lam) (μ:=μ) gp hp Rc D E
  have U:=moving_quartic_UV_joint_first_packed (P:=A) Rc F h
  have RT:Tendsto r L atTop:=moving_physical_radius_joint_UV (P:=A) Rc
  have bd:∀ᶠ w in L,‖q w-ads‖≤K/r w:=by
    filter_upwards [U.norm.eventually (Iio_mem_nhds (lt_add_one ‖unitRadial‖)),RT.eventually (eventually_gt_atTop (0:ℝ))] with w H rp
    change ‖(r w:ℂ) • (q w-ads)‖<K at H
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at H
    exact (le_div_iff₀ rp).mpr ((mul_comm _ _).trans_le H.le)
  have J:Tendsto q L (𝓝 ads):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have h0:Tendsto (fun w=>K/r w) L (𝓝 0):=by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp RT).const_mul K
    filter_upwards [bd,h0.eventually (Iio_mem_nhds ep)] with w H hw
    rw [dist_eq_norm]
    exact H.trans_lt hw
  exact actual_joint_UV_common_frequency_envelope γ lam J RT kp bd T

#print axioms original_quartic_joint_UV_frequency_coefficient_envelope
end AdS4CFT3.Scalar.Thermal.Homogeneous

