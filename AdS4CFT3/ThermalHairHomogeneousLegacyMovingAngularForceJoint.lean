import AdS4CFT3.ThermalHairHomogeneousLegacyMovingTipGradientDerivative
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingTipForce

/-! # Regular physical Schur force in the original moving family

Use a literal moving radius R(s)+t and the original
physical problem, so the pointwise exact KG force identity
and the joint limits of the original scalar gradient and
second derivative can be connected without introducing
singular quotients at the tip.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem original_quartic_moving_force_pointwise
    {R γ lam μ h s t:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (E:QBFArealEquilibria R γ s (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (tp:0<t)
    (End:OriginalIndividualTipFluxEnd R γ h s m χ φ):
    let A:=legacyQuarticProblem R γ lam μ s h m χ φ
    let r:=R+t
    Tip.forceRatio (physicalBackground A.d A.s A.Z A.p A.b A.M A.g r)=
      -r^3*deriv (deriv (qBFFamilySlice φ s)) r-2*r^2*deriv (qBFFamilySlice φ s) r+
        γ*r^4*(deriv (qBFFamilySlice φ s) r)^3:=by
  let r:=R+t
  have hr:R<r:=by dsimp [r];linarith
  exact original_quartic_angular_force_ratio_regular (lam:=lam) (μ:=μ) E hr (End.speedPositive _ hr).ne'

theorem original_quartic_moving_tip_gradient_joint_zero
    {R δ:ℝ→ℝ} {b γ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    Tendsto (fun w:ℝ×ℝ=>deriv (qBFFamilySlice φ w.1) (R w.1+w.2))
      (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0):=by
  let L:Filter (ℝ×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  let r:=fun w:ℝ×ℝ=>R w.1+w.2
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) L (𝓝 b):=tendsto_fst
  have R1:=Rc.tendsto.comp fr
  rw [Rb] at R1
  have T:Tendsto r L (𝓝 1):=by
    simpa only [r,Function.comp_apply,add_zero] using R1.add
      (tendsto_snd.mono_right nhdsWithin_le_nhds:Tendsto (Prod.snd:ℝ×ℝ→ℝ) L (𝓝 0))
  have tp:∀ᶠ w:ℝ×ℝ in L,0<w.2:=tendsto_snd.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>](0:ℝ))
  have H:Tendsto (fun w=>r w^2*deriv (qBFFamilySlice φ w.1) (r w)) L (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound (D.comp fr)
    filter_upwards [fr.eventually E,tp] with w H wt
    exact H.grad _ (by dsimp [r];linarith)
  apply (show Tendsto (fun w=>(r w^2*deriv (qBFFamilySlice φ w.1) (r w))/(r w)^2) L (𝓝 0) by
    simpa [Pi.div_def] using H.div (T.pow 2) (by norm_num:(1:ℝ)^2≠0)).congr'
  filter_upwards [T.eventually (Ioi_mem_nhds zero_lt_one)] with w hw
  change 0<r w at hw
  field_simp [hw.ne'] <;> rfl

theorem joint_regular_force_expression_zero
    {X:Type*} {L:Filter X} {r p p':X→ℝ} {γ:ℝ}
    (R:Tendsto r L (𝓝 1)) (P:Tendsto p L (𝓝 0)) (Q:Tendsto p' L (𝓝 0)):
    Tendsto (fun w=> -r w^3*p' w-2*r w^2*p w+γ*r w^4*(p w)^3) L (𝓝 0):=by
  simpa using ((((R.pow 3).neg.mul Q).sub (((R.pow 2).const_mul 2).mul P))).add (((R.pow 4).const_mul γ).mul (P.pow 3))

theorem original_quartic_moving_angular_force_joint_zero
    {R δ:ℝ→ℝ} {b γ lam μ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    Tendsto (fun w=>Tip.forceRatio (movingAngularPhysicalBackground (movingLegacyQuartic R γ lam μ h m χ φ) w))
      (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0):=by
  let L:Filter (ℝ×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  let r:=fun w:ℝ×ℝ=>R w.1+w.2
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) L (𝓝 b):=tendsto_fst
  have R1:=Rc.tendsto.comp fr
  rw [Rb] at R1
  have T:Tendsto r L (𝓝 1):=by
    simpa only [r,Function.comp_apply,add_zero] using R1.add
      (tendsto_snd.mono_right nhdsWithin_le_nhds:Tendsto (Prod.snd:ℝ×ℝ→ℝ) L (𝓝 0))
  have P:=original_quartic_moving_tip_gradient_joint_zero Rc Rb D E
  have Q:=original_quartic_moving_flux_derivative_joint_zero gp Rc Rb D E Ends
  have W:=joint_regular_force_expression_zero (γ:=γ) T P Q
  apply W.congr'
  have tp:∀ᶠ w:ℝ×ℝ in L,0<w.2:=tendsto_snd.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>](0:ℝ))
  filter_upwards [fr.eventually E,fr.eventually Ends,tp] with w E0 End wt
  exact (original_quartic_moving_force_pointwise (lam:=lam) (μ:=μ) E0.onShell wt End).symm

#print axioms original_quartic_moving_angular_force_joint_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous

