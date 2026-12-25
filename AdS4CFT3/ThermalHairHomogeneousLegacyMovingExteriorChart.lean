import AdS4CFT3.ThermalHairHomogeneousLegacyMovingFiniteGeometry
import AdS4CFT3.ThermalHairPolarJointPhysicalUnpackedCoordinates
import AdS4CFT3.ThermalHairPolarMovingFinitePhysicalTransfer

/-! # Original physical joint exterior chart on a moving annulus

The actual original compact coordinates are jointly
continuous at every fixed positive distance. On an
annulus [a,c] translated from the genuine horizon use
that same distance variable, while preserving the actual
areal radius R(s)+t in the physical Cauchy matrix. This
proves the joint original finite moving-transfer chart
condition, not a fixed-background surrogate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency Polar.FiniteTransfer Window
open scoped Topology

abbrev OriginalMovingRealExterior (R:ℝ→ℝ) (γ lam μ h a:ℝ) (m χ φ:QBFArealChart→ℝ) (s:ℝ):=
  let A:=legacyQuarticProblem (R s) γ lam μ s h m χ φ
  RealExterior (R s+a) A.d A.s A.Z (qBFFamilySlice φ s) A.p h

theorem actual_original_joint_moving_exterior_chart
    {R δ:ℝ→ℝ} {b γ lam μ h a c:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (ap:0<a) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (H:∀s,OriginalMovingRealExterior R γ lam μ h a m χ φ s):
    JointExteriorChartContinuity (fun s=>shiftedRayChart (R s) a c (H s).chart) b:=by
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  let K:=Icc a c
  let r:=fun w:ℝ×K=>R w.1+w.2.val
  let d:=fun w:ℝ×K=>(A w.1).d (r w)
  let S:=fun w:ℝ×K=>(A w.1).s (r w)
  let Z:=fun w:ℝ×K=>(A w.1).Z (r w)
  let p:=fun w:ℝ×K=>(A w.1).p (r w)
  let B:=fun w:ℝ×K=>(A w.1).b (r w)
  let M:=fun w:ℝ×K=>(A w.1).M (r w)
  let F:=fun w:ℝ×K=>(w.1,w.2.val)
  have FC:Continuous F:=continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have J(t:K):JointOrdinaryPhysicalCoordinates r d S Z p B M (b,t):=by
    have tp:0<t.val:=ap.trans_le t.property.1
    have rp:0<r (b,t):=by change 0<R b+t.val;rw [Rb];linarith
    have RT:ContinuousAt r (b,t):=(Rc.comp continuous_fst.continuousAt).add (continuous_subtypeVal.continuousAt.comp continuous_snd.continuousAt)
    have L:Tendsto F (𝓝 (b,t)) (𝓝 (b,t.val)):=FC.continuousAt.tendsto
    have C:=original_quartic_annular_joint_continuity (lam:=lam) (μ:=μ) gp Rc Rb D E t.val tp
    have T:ContinuousAt (fun w:ℝ×K=>movingZeroAngleCoordinates A (F w)) (b,t):=C.tendsto.comp L
    have T0:ContinuousAt (fun w:ℝ×K=>(![d w,S w/(r w)^2,r w*Z w-2*S w,(r w)^2*p w,r w*B w,(r w)⁻¹^2,M w]:Fin 7→ℝ)) (b,t):=by
      apply T.congr
      apply Eventually.of_forall
      intro w
      change physicalCoordinates (A w.1).d (A w.1).s (A w.1).Z (A w.1).p (A w.1).b (A w.1).M (A w.1).g 0 (r w)=_
      funext i;fin_cases i <;> simp [physicalCoordinates,physicalPath,physicalData,ellR,toCoordinates,d,S,Z,p,B,M]
    exact compact_zero_angle_to_ordinary_joint_continuity r d S Z p B M RT rp.ne' T0
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro t;exact Complex.continuous_ofReal.continuousAt.comp (J t).radius
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(d w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).lapse
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows (shiftedRayPoint (R w.1) a c w.2)).1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(S w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).speed
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows (shiftedRayPoint (R w.1) a c w.2)).2.1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(Z w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).redshift
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows (shiftedRayPoint (R w.1) a c w.2)).2.2.1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(p w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).gradient
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows (shiftedRayPoint (R w.1) a c w.2)).2.2.2.1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(B w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).force
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows (shiftedRayPoint (R w.1) a c w.2)).2.2.2.2.1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(M w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).mass
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows (shiftedRayPoint (R w.1) a c w.2)).2.2.2.2.2.symm)

#print axioms actual_original_joint_moving_exterior_chart
end AdS4CFT3.Scalar.Thermal.Homogeneous
