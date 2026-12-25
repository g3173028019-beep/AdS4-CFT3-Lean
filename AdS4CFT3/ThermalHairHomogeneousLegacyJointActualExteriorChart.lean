import AdS4CFT3.ThermalHairHomogeneousLegacyMovingFiniteGeometry
import AdS4CFT3.ThermalHairPolarJointPhysicalUnpackedCoordinates
import AdS4CFT3.ThermalHairPolarJointActualRayContinuity

/-! # Genuine original near-bald joint finite exterior chart

The verified original moving compact physical coordinate
family is continuous at every positive moving distance.
Take any common physical exterior starting radius a>1;
for each fixed absolute r≥a use exactly t=r−R(s), not a
frozen radius. The compact coordinates then give the six
literal ordinary original real lapse/speed/redshift/
scalar force data. This connects the actual old family to
the true original compatible-ray continuity theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency Polar.FiniteTransfer Window
open scoped Topology

abbrev OriginalQuarticRealExterior (R:ℝ→ℝ) (γ lam μ h a:ℝ) (m χ φ:QBFArealChart→ℝ) (s:ℝ):=
  let A:=legacyQuarticProblem (R s) γ lam μ s h m χ φ
  RealExterior a A.d A.s A.Z (qBFFamilySlice φ s) A.p h

theorem actual_original_joint_exterior_chart
    {R δ:ℝ→ℝ} {b γ lam μ h a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (a0:1<a) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (H:∀s,OriginalQuarticRealExterior R γ lam μ h a m χ φ s):
    JointRayGeometryContinuity (fun s=>(H s).chart) b:=by
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  let K:=Ici a
  let d:=fun w:ℝ×K=>(A w.1).d w.2.val
  let S:=fun w:ℝ×K=>(A w.1).s w.2.val
  let Z:=fun w:ℝ×K=>(A w.1).Z w.2.val
  let p:=fun w:ℝ×K=>(A w.1).p w.2.val
  let B:=fun w:ℝ×K=>(A w.1).b w.2.val
  let M:=fun w:ℝ×K=>(A w.1).M w.2.val
  let r:=fun w:ℝ×K=>w.2.val
  let shift:=fun w:ℝ×K=>(w.1,w.2.val-R w.1)
  have J(t:K):JointOrdinaryPhysicalCoordinates r d S Z p B M (b,t):=by
    have at0:a≤t.val:=t.property
    have tp:0<t.val-1:=by linarith
    have tpos:0<t.val:=by linarith
    have dr:ContinuousAt r (b,t):=(continuous_subtypeVal.comp continuous_snd).continuousAt
    have F:ContinuousAt shift (b,t):=continuous_fst.continuousAt.prodMk (dr.sub (Rc.comp continuous_fst.continuousAt))
    have FT:Tendsto shift (𝓝 (b,t)) (𝓝 (b,t.val-1)):=by simpa [shift,Rb] using F.tendsto
    have C:=original_quartic_annular_joint_continuity (lam:=lam) (μ:=μ) gp Rc Rb D E (t.val-1) tp
    have T:ContinuousAt (fun w:ℝ×K=>movingZeroAngleCoordinates A (shift w)) (b,t):=by
      change Tendsto (fun w:ℝ×K=>movingZeroAngleCoordinates A (shift w)) (𝓝 (b,t)) (𝓝 (movingZeroAngleCoordinates A (shift (b,t))))
      rw [show shift (b,t)=(b,t.val-1) by simp [shift,Rb]]
      exact C.tendsto.comp FT
    have T0:ContinuousAt (fun w:ℝ×K=>(![d w,S w/(r w)^2,r w*Z w-2*S w,(r w)^2*p w,r w*B w,(r w)⁻¹^2,M w]:Fin 7→ℝ)) (b,t):=by
      apply T.congr
      apply Eventually.of_forall
      intro w
      have R0:movingPhysicalRadius A (shift w)=r w:=by change R w.1+(w.2.val-R w.1)=w.2.val;ring
      change physicalCoordinates (A w.1).d (A w.1).s (A w.1).Z (A w.1).p (A w.1).b (A w.1).M (A w.1).g 0 (movingPhysicalRadius A (shift w))=_
      rw [R0]
      funext i;fin_cases i <;> simp [physicalCoordinates,physicalPath,physicalData,ellR,toCoordinates,d,S,Z,p,B,M,r]
    exact compact_zero_angle_to_ordinary_joint_continuity r d S Z p B M dr tpos.ne' T0
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(d w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).lapse
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows w.2).1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(S w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).speed
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows w.2).2.1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(Z w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).redshift
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows w.2).2.2.1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(p w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).gradient
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows w.2).2.2.2.1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(B w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).force
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows w.2).2.2.2.2.1.symm)
  · intro t
    have C:ContinuousAt (fun w:ℝ×K=>(M w:ℂ)) (b,t):=Complex.continuous_ofReal.continuousAt.comp (J t).mass
    exact C.congr (Eventually.of_forall fun w=>((H w.1).realRows w.2).2.2.2.2.2.symm)

#print axioms actual_original_joint_exterior_chart
end AdS4CFT3.Scalar.Thermal.Homogeneous
