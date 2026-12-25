import AdS4CFT3.ThermalHairPolarJointPhysicalUnpackedCoordinates
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingFiniteGeometry
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingTipGradientDerivative

/-! # Literal moving physical coefficient profiles for the joint horizon slab

The old areal family produces the four physical regular
metric functions and five matter/geometry functions used
by the actual canonical horizon chart. The true joint
positive-distance and tip limits are expressed on the
same tuple of functions, ready for the unique physical
closed-slab extension. This does not posit any joint C²
regularity in the family parameters.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency
open scoped Topology

def originalMovingMetricProfile (R:ℝ→ℝ) (m χ:QBFArealChart→ℝ) (w:ℝ×ℝ):Fin 4→ℝ:=
  let r:=R w.1+w.2
  let d:=qBFMetricLapse χ w.1
  let S:=legacyArealSpeed d (qBFMetricBlack m w.1)
  ![S r,deriv S r,deriv d r/d r,w.2/S r]

def originalMovingMatterProfile (R:ℝ→ℝ) (χ φ:QBFArealChart→ℝ) (h:ℝ) (w:ℝ×ℝ):Fin 5→ℝ:=
  let r:=R w.1+w.2
  let p:=deriv (qBFFamilySlice φ w.1)
  ![qBFMetricLapse χ w.1 r,p r,deriv p r,qBFQuarticForce h (φ (w.1,r)),qBFQuarticCurvature h (φ (w.1,r))]

theorem original_moving_metric_positive_distance_continuity
    {R δ:ℝ→ℝ} {b γ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    ∀t>0,ContinuousAt (originalMovingMetricProfile R m χ) (b,t)∧
      ContinuousAt (originalMovingMatterProfile R χ φ h) (b,t):=by
  intro t tp
  let A:=movingLegacyQuartic R γ 1 1 h m χ φ
  let r:=fun w:ℝ×ℝ=>R w.1+w.2
  let d:=fun w:ℝ×ℝ=>(A w.1).d (r w)
  let S:=fun w:ℝ×ℝ=>(A w.1).s (r w)
  let Z:=fun w:ℝ×ℝ=>(A w.1).Z (r w)
  let p:=fun w:ℝ×ℝ=>(A w.1).p (r w)
  let B:=fun w:ℝ×ℝ=>(A w.1).b (r w)
  let M:=fun w:ℝ×ℝ=>(A w.1).M (r w)
  have RT:ContinuousAt r (b,t):=(Rc.comp continuous_fst.continuousAt).add continuous_snd.continuousAt
  have rp:0<r (b,t):=by change 0<R b+t;rw [Rb];linarith
  have N:=original_quartic_annular_joint_continuity (lam:=1) (μ:=1) gp Rc Rb D E t tp
  have C0:ContinuousAt (fun w:ℝ×ℝ=>(![d w,S w/(r w)^2,r w*Z w-2*S w,(r w)^2*p w,r w*B w,(r w)⁻¹^2,M w]:Fin 7→ℝ)) (b,t):=by
    apply N.congr
    apply Eventually.of_forall
    intro w
    change physicalCoordinates (A w.1).d (A w.1).s (A w.1).Z (A w.1).p (A w.1).b (A w.1).M (A w.1).g 0 (r w)=_
    funext i;fin_cases i <;> simp [physicalCoordinates,physicalPath,physicalData,ellR,toCoordinates,d,S,Z,p,B,M]
  have C:=compact_zero_angle_to_ordinary_joint_continuity r d S Z p B M RT rp.ne' C0
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) (𝓝 (b,t)) (𝓝 b):=continuous_fst.continuousAt
  have ft:Tendsto (Prod.snd:ℝ×ℝ→ℝ) (𝓝 (b,t)) (𝓝 t):=continuous_snd.continuousAt
  have gt:∀ᶠ w:ℝ×ℝ in 𝓝 (b,t),0<w.2:=ft.eventually (Ioi_mem_nhds tp)
  have O:∀ᶠ w:ℝ×ℝ in 𝓝 (b,t),ActualQuarticWeightedEnvelope R γ h m χ φ mom w.1 (δ w.1):=fr.eventually E
  have K:∀ᶠ w:ℝ×ℝ in 𝓝 (b,t),OriginalIndividualTipFluxEnd (R w.1) γ h w.1 m χ φ:=fr.eventually Ends
  have sp:0<S (b,t):=Ends.self_of_nhds.speedPositive _ (by change R b<R b+t;linarith)
  have density:ContinuousAt (fun w:ℝ×ℝ=>deriv (qBFMetricLapse χ w.1) (r w)/qBFMetricLapse χ w.1 (r w)) (b,t):=by
    apply ((continuousAt_const.mul RT).mul (C.gradient.pow 2)).congr
    filter_upwards [O,gt] with w J wt
    have hr:R w.1<r w:=by dsimp [r];linarith
    rw [(J.onShell.background.lapse _ hr).deriv]
    change γ*r w*p w^2=γ*r w*p w^2*qBFMetricLapse χ w.1 (r w)/qBFMetricLapse χ w.1 (r w)
    exact (mul_div_cancel_right₀ _ (show qBFMetricLapse χ w.1 (r w)≠0 from (Real.exp_pos _).ne')).symm
  have speedPrime:ContinuousAt (fun w:ℝ×ℝ=>deriv (legacyArealSpeed (qBFMetricLapse χ w.1) (qBFMetricBlack m w.1)) (r w)) (b,t):=by
    apply (C.redshift.sub (((continuousAt_const.mul RT).mul (C.gradient.pow 2)).mul C.speed)).congr
    filter_upwards [O,gt] with w J wt
    have hr:R w.1<r w:=by dsimp [r];linarith
    rw [(legacy_areal_speed_radial_jet J.onShell hr).deriv]
    change legacyArealRedshift _ _ _ _ _ _-γ*r w*p w^2*S w=_
    unfold legacyArealRedshift
    change qBFMetricLapse χ w.1 (r w)*legacyArealDrive γ (fun r=>qBFPotential h (φ (w.1,r))) (r w)-S w/r w+γ*r w*p w^2*S w-γ*r w*p w^2*S w=_
    rw [add_sub_cancel_right]
    rfl
  have gradPrime:ContinuousAt (fun w:ℝ×ℝ=>deriv (deriv (qBFFamilySlice φ w.1)) (r w)) (b,t):=by
    have Q:ContinuousAt (fun w=>d w*B w/S w-2*p w/r w-Z w*p w/S w+γ*r w*(p w)^3) (b,t):=
      ((((C.lapse.mul C.force).div C.speed sp.ne').sub ((continuousAt_const.mul C.gradient).div RT rp.ne')).sub
        ((C.redshift.mul C.gradient).div C.speed sp.ne')).add ((continuousAt_const.mul RT).mul (C.gradient.pow 3))
    apply Q.congr
    filter_upwards [O,K,gt] with w J K wt
    have hr:R w.1<r w:=by dsimp [r];linarith
    exact (legacy_areal_gradient_radial_jet J.onShell hr (K.speedPositive _ hr).ne').deriv.symm
  refine ⟨continuousAt_pi.mpr ?_,continuousAt_pi.mpr ?_⟩
  · intro i;fin_cases i
    · exact C.speed
    · exact speedPrime
    · exact density
    · exact continuous_snd.continuousAt.div C.speed sp.ne'
  · intro i;fin_cases i
    · exact C.lapse
    · exact C.gradient
    · exact gradPrime
    · exact C.force
    · exact C.mass

#print axioms original_moving_metric_positive_distance_continuity
end AdS4CFT3.Scalar.Thermal.Homogeneous
