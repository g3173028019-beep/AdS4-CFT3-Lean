import AdS4CFT3.ThermalHairHomogeneousLegacyMovingFiniteGeometry
import AdS4CFT3.ThermalHairHomogeneousLegacyJointTipSpeedCoefficients
import AdS4CFT3.ThermalHairPolarJointBoundaryOpticalClock
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Actual original boundary-normalized optical clock at the moving matching point

The original quartic family supplies exactly the joint
positive-distance speed S and uniform UV S/r²→1. The
true boundary-normalized optical primitive thus has a
single integrable reciprocal-speed tail ≤2/t² on the
moving-distance coordinate. Its value at R(s)+a depends
continuously on the original background parameter. This
retains the actual exp(z τ) normalization of advanced to
stationary Cauchy data; no frequency-dependent arbitrary
rescaling of the physical source columns is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real MeasureTheory
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency
open scoped Topology

theorem original_quartic_joint_speed_continuity
    {R δ:ℝ→ℝ} {b γ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    ∀t>0,ContinuousAt (fun w:ℝ×ℝ=>movingOriginalSpeed R m χ w.1 w.2) (b,t):=by
  intro t tp
  let A:=movingLegacyQuartic R γ 1 1 h m χ φ
  let x:=movingZeroAngleCoordinates A
  let r:=fun w:ℝ×ℝ=>R w.1+w.2
  let S:=fun w:ℝ×ℝ=>movingOriginalSpeed R m χ w.1 w.2
  have C:=original_quartic_annular_joint_continuity (lam:=1) (μ:=1) gp Rc Rb D E t tp
  have RT:ContinuousAt r (b,t):=(Rc.comp continuous_fst.continuousAt).add continuous_snd.continuousAt
  have F:ContinuousAt (fun w=>x w 1) (b,t):=(continuous_apply 1).continuousAt.comp C
  have rp:0<r (b,t):=by change 0<R b+t;rw [Rb];linarith
  apply ((RT.pow 2).mul F).congr
  filter_upwards [RT.tendsto.eventually (Ioi_mem_nhds rp)] with w h
  change r w^2*(S w/(r w)^2)=S w
  field_simp [show r w≠0 from h.ne']

theorem original_quartic_joint_reciprocal_speed_tail
    {R δ:ℝ→ℝ} {b γ h a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0)) (ap:0<a)
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    ∃c:ℝ,a≤c∧0<c∧∀ᶠ s in 𝓝 b,∀t≥c,|1 / movingOriginalSpeed R m χ s t|≤2/t^2:=by
  let A:=movingLegacyQuartic R γ 1 1 h m χ φ
  let L:=𝓝 b ×ˢ (atTop:Filter ℝ)
  let r:=movingPhysicalRadius A
  let x:=movingZeroAngleCoordinates A
  have U:=original_quartic_moving_UV_from_envelope (lam:=1) (μ:=1) gp hp Rc D E
  have F:Tendsto (fun w=>x w 1) L (𝓝 1):=by simpa [x,uvOrigin] using (tendsto_pi_nhds.mp U.coordinates) 1
  have r0:∀ᶠ s in 𝓝 b,0<R s:=by apply Rc.tendsto.eventually;rw [Rb];exact Ioi_mem_nhds zero_lt_one
  have B:∀ᶠ w:ℝ×ℝ in L,1/2<x w 1∧0<R w.1:=
    (F.eventually (Ioi_mem_nhds (by norm_num))).and (tendsto_fst.eventually r0)
  obtain ⟨W,WN,V,VN,J⟩:=Filter.mem_prod_iff.mp B
  obtain ⟨e,EV⟩:=eventually_atTop.mp VN
  let c:=max a e
  have ac:a≤c:=le_max_left _ _
  have ec:e≤c:=le_max_right _ _
  have cp:0<c:=ap.trans_le ac
  refine ⟨c,ac,cp,?_⟩
  filter_upwards [WN] with s hs
  intro t ht
  have H:=J (show (s,t)∈W×ˢV from ⟨hs,EV t (ec.trans ht)⟩)
  change 1/2 < movingOriginalSpeed R m χ s t/(R s+t)^2∧0<R s at H
  have tp:=cp.trans_le ht
  have rp:0<R s+t:=by linarith [H.2]
  have S:(R s+t)^2/2 < movingOriginalSpeed R m χ s t:=by
    have h:1/2*(R s+t)^2 < movingOriginalSpeed R m χ s t:=(lt_div_iff₀ (by positivity:(0:ℝ)<(R s+t)^2)).mp H.1
    linarith
  have S0:0 < movingOriginalSpeed R m χ s t:=lt_trans (by positivity) S
  rw [abs_of_pos (one_div_pos.mpr S0)]
  apply (div_le_div_iff₀ S0 (by positivity:(0:ℝ)<t^2)).mpr
  nlinarith [sq_nonneg (R s),mul_pos H.2 tp,S]

theorem actual_original_joint_boundary_normalized_clock
    {R δ:ℝ→ℝ} {b γ h a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0)) (ap:0<a)
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (pos:∀s,∀r>R s,0<legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s) r)
    (cont:∀s,∀r>R s,ContinuousAt (legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s)) r)
    (τ:ℝ→ℝ→ℝ)
    (τd:∀ᶠ s in 𝓝 b,∀r>R s,HasDerivAt (τ s) (1/legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s) r) r)
    (τUV:∀ᶠ s in 𝓝 b,Tendsto (τ s) atTop (𝓝 0)):
    ContinuousAt (fun s=>τ s (R s+a)) b:=by
  obtain ⟨c,ac,cp,B⟩:=original_quartic_joint_reciprocal_speed_tail gp hp Rc Rb D ap E
  let S:=movingOriginalSpeed R m χ
  let T:=fun s t=>τ s (R s+t)
  have P:∀s,∀t≥a,0<S s t:=fun s t ht=>pos s _ (by linarith [ap])
  have C:∀s,ContinuousOn (S s) (Ici a):=by
    intro s t ht
    exact ((cont s (R s+t) (by linarith [show a≤t from ht])).comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have J(t:ℝ)(ht:a≤t):ContinuousAt (fun w:ℝ×ℝ=>S w.1 w.2) (b,t):=
    original_quartic_joint_speed_continuity gp Rc Rb D E t (ap.trans_le ht)
  have d0:∀ᶠ s in 𝓝 b,∀t≥a,HasDerivAt (T s) (1/S s t) t:=by
    filter_upwards [τd] with s h
    intro t ht
    have Q:HasDerivAt (fun t:ℝ=>R s+t) 1 t:=(hasDerivAt_id' t).const_add (R s)
    simpa [T,S,movingOriginalSpeed,Function.comp_def] using (h (R s+t) (by linarith [ap])).comp t Q
  have L:∀ᶠ s in 𝓝 b,Tendsto (T s) atTop (𝓝 0):=τUV.mono fun s h=>h.comp (tendsto_atTop_add_const_left atTop (R s) tendsto_id)
  have I:IntegrableOn (fun t:ℝ=>2/t^2) (Ioi c):=by
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num:(-(2:ℝ))< -1) cp).const_mul 2).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.rpow_neg (cp.trans ht).le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,div_eq_mul_inv]
  exact actual_joint_normalized_optical_clock ac S T (fun t=>2/t^2) P C J I d0 L B

#print axioms actual_original_joint_boundary_normalized_clock
end AdS4CFT3.Scalar.Thermal.Homogeneous
