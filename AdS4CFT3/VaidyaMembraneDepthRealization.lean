import AdS4CFT3.VaidyaMembraneDepthField

/-!
# A physical bulk graph realizes the optimized large-area functional

Measurable pointwise maximizers alone need not be actual HRT embedding
profiles. For a boundary graph whose normal velocity has ordinary
measurable partial derivatives, construct the optimal smooth depth
and its two actual EF tangent jets. Under the previously explicit
integrable envelope, these finite-scale surfaces *realize* the limiting
membrane area. This concerns maximization over depth at fixed projected
boundary graph, and not minimization over boundary graphs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.VaidyaMembrane
open AdS4CFT3.VaidyaGeometry

def depthSlope (v : ℝ) := -8*v/(3*(criticalDepth v)^2)

theorem critical_depth_deriv {v : ℝ} (V : v^2<1) : HasDerivAt criticalDepth (depthSlope v) v := by
  have M : 0<4*(1-v^2) := by linarith only [V]
  have D : HasDerivAt (fun x:ℝ=>4*(1-x^2)) (-8*v) v := by
    apply ((((hasDerivAt_id' v).pow 2).const_sub 1).const_mul 4).congr_deriv; ring
  exact radius_velocity M D

theorem depth_slope_meas : Measurable depthSlope := by
  have Y := critical_measurable; unfold depthSlope; fun_prop

/-- If slope jets are obtained directly from a C² boundary embedding,
this supplies either of the partial normal-velocity derivatives. -/
theorem normal_velocity_derivative {u p : ℝ→ℝ} {x du dp : ℝ} (U : HasDerivAt u du x) (P : HasDerivAt p dp x) :
    HasDerivAt (fun t=>normalSpeed (u t) (p t))
      ((du*(1+(p x)^2)-u x*p x*dp)/(sqrt (1+(p x)^2))^3) x := by
  have q : 0<1+(p x)^2 := by positivity
  have d := (((P.pow 2).const_add 1).sqrt q.ne')
  apply (U.fun_div d (sqrt_pos.mpr q).ne').congr_deriv
  dsimp only [Pi.pow_apply]; field_simp [(sqrt_pos.mpr q).ne']
  rw [sq_sqrt q.le]; norm_num <;> ring

namespace LargeChart

structure VelocityJets (C : LargeChart) where
  tRate : ℝ×ℝ→ℝ
  yRate : ℝ×ℝ→ℝ
  measurableT : Measurable tRate
  measurableY : Measurable yRate
  subluminal : ∀s∈C.region,(C.velocity s)^2<1
  time_jet : ∀s∈C.region,HasDerivAt (fun t=>C.velocity (t,s.2)) (tRate s) s.1
  space_jet : ∀s∈C.region,HasDerivAt (fun y=>C.velocity (s.1,y)) (yRate s) s.2

def liftSelected (C : LargeChart) (J : C.VelocityJets) : LargeChart where
  region := C.region
  measurable := C.measurable
  X := C.X
  Z := fun t y=>C.selected (t,y)
  timeSlope := C.timeSlope
  spaceSlope := C.spaceSlope
  timeDepth := fun s=>depthSlope (C.velocity s)*J.tRate s
  spaceDepth := fun s=>depthSlope (C.velocity s)*J.yRate s
  mDepth := critical_measurable.comp C.velocity_measurable
  mTimeSlope := C.mTimeSlope
  mSpaceSlope := C.mSpaceSlope
  mTimeDepth := (depth_slope_meas.comp C.velocity_measurable).mul J.measurableT
  mSpaceDepth := (depth_slope_meas.comp C.velocity_measurable).mul J.measurableY
  depthPositive := fun s S=>(critical_geometry (J.subluminal s S)).1
  xTime := C.xTime
  xSpace := C.xSpace
  zTime := fun s S=>(critical_depth_deriv (J.subluminal s S)).comp s.1 (J.time_jet s S)
  zSpace := fun s S=>(critical_depth_deriv (J.subluminal s S)).comp s.2 (J.space_jet s S)

theorem chosen_area_limit (C : LargeChart) (J : C.VelocityJets) {b : ℝ} (b0 : 0<b)
    (H : IntegrableOn ((C.liftSelected J).bound b) C.region) :
    Tendsto (fun K=>(C.liftSelected J).area K b/K^2) atTop (𝓝 (∫s in C.region,C.membraneValue b s)) := by
  have L := (C.liftSelected J).integrated_slab_limit b0 H
  have E (s) : (C.liftSelected J).effective b s=C.membraneValue b s := by
    change _=sqrt (1+(C.spaceSlope s)^2)/b^2*localRate (criticalDepth (C.velocity s)) (C.velocity s)
    unfold effective; change sqrt (1+(C.spaceSlope s)^2)*localRate (criticalDepth (C.velocity s)) (C.velocity s)/b^2=_
    ring
  simp_rw [E] at L; exact L

end LargeChart
#print axioms LargeChart.chosen_area_limit
end AdS4CFT3.VaidyaMembrane
