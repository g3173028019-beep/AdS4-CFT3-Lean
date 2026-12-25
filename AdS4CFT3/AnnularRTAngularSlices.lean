import AdS4CFT3.AnnularRTAngularArea
import AdS4CFT3.AnnularRTPhysicalGap

/-!
# Circle-by-circle comparison for non-axisymmetric annuli

The circumference coordinate is an honest chart coordinate, not an
assumption that the other two coordinates are independent of angle.
Each fiber can have different folds, turning height and cutoff angles.
The actual two-dimensional Gram density bounds its one-dimensional
charged support from below. The physical perimeter is subtracted only
at the true common Poincaré height.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

structure AngleGraph where
  height : ℝ→ℝ→ℝ
  logScale : ℝ→ℝ→ℝ

def AngleGraph.fiber (g : AngleGraph) (θ : ℝ) : MeridianCurve :=
  ⟨fun s=>g.height s θ,fun s=>g.logScale s θ,deriv (fun s=>g.height s θ),deriv (fun s=>g.logScale s θ)⟩

def AngleGraph.X (g : AngleGraph) (s θ : ℝ) := polarPoint (g.height s θ) (g.logScale s θ) θ
def AngleGraph.sTangent (g : AngleGraph) (s θ : ℝ) :=
  polarTangent (g.height s θ) (g.logScale s θ) θ ((g.fiber θ).heightRate s) ((g.fiber θ).scaleRate s) 0
def AngleGraph.θTangent (g : AngleGraph) (s θ : ℝ) :=
  polarTangent (g.height s θ) (g.logScale s θ) θ (deriv (g.height s) θ) (deriv (g.logScale s) θ) 1
def AngleGraph.density (g : AngleGraph) (s θ : ℝ) := areaGram (g.X s θ) (g.sTangent s θ) (g.θTangent s θ)

theorem chart_derivatives {g : AngleGraph} {s θ : ℝ} (I : g.height s θ∈Ioo (0:ℝ) 1)
    (h₁ : DifferentiableAt ℝ (fun x=>g.height x θ) s) (u₁ : DifferentiableAt ℝ (fun x=>g.logScale x θ) s)
    (h₂ : DifferentiableAt ℝ (g.height s) θ) (u₂ : DifferentiableAt ℝ (g.logScale s) θ) :
    VelocityAt (fun x=>g.X x θ) (g.sTangent s θ) s ∧ VelocityAt (g.X s) (g.θTangent s θ) θ :=
  ⟨true_polar_tangent I h₁.hasDerivAt u₁.hasDerivAt (hasDerivAt_const s θ),
    true_polar_tangent I h₂.hasDerivAt u₂.hasDerivAt (hasDerivAt_id' θ)⟩

theorem true_slice_cost {g : AngleGraph} {s θ : ℝ} (I : g.height s θ∈Ioo (0:ℝ) 1) :
    (g.fiber θ).cost s≤g.density s θ := by
  unfold AngleGraph.density AngleGraph.X AngleGraph.sTangent AngleGraph.θTangent
  rw [true_angle_area I]
  exact angular_fiber_lower I _ _ _ _

def AngleGraph.cutCost (g : AngleGraph) (D : MeridianCuts) (θ δ : ℝ) := ∫s in D.left δ..D.right δ,g.density s θ
def AngleGraph.sliceRen (g : AngleGraph) (D : MeridianCuts) (b d θ δ : ℝ) := g.cutCost D θ δ-(exp b+exp d)/δ

theorem fiber_calibration {g : AngleGraph} {a δ θ : ℝ} (A : a∈Ioo (0:ℝ) 1) (D : MeridianCuts)
    (G : D.good (g.fiber θ) a δ) (J : IntervalIntegrable (fun s=>g.density s θ) volume (D.left δ) (D.right δ)) :
    waistCharge a*D.width (g.fiber θ) δ+endSupport a (D.leftAngle δ)+endSupport a (D.rightAngle δ)
      ≤g.cutCost D θ δ-angleCounter a (D.leftAngle δ)-angleCounter a (D.rightAngle δ) := by
  have H := regulated_support A (g.fiber θ) D G
  obtain ⟨o,p,C,T,_,_,_⟩ := G
  have O := o.trans p
  have K : ContinuousOn (g.fiber θ).cost (uIcc (D.left δ) (D.right δ)) := by
    rw [uIcc_of_le O]; exact MeridianCurve.cost_cont C (fun s S=>(T s S).1)
  have M := intervalIntegral.integral_mono_on (μ:=volume) O K.intervalIntegrable J
    (fun s S=>true_slice_cost (g:=g) (s:=s) (θ:=θ) ⟨(T s S).1,(T s S).2.trans_lt A.2⟩)
  unfold MeridianCuts.renormalized MeridianCuts.regulated at H
  unfold AngleGraph.cutCost; linarith

theorem physical_fiber_barrier {g : AngleGraph} {D : MeridianCuts} {a w b d θ area : ℝ}
    (A : a∈Ioo (0:ℝ) 1) (UV : D.approaches (g.fiber θ) a w) (E : PhysicalEnds (g.fiber θ) D a b d)
    (integrableCut : ∀ᶠ δ in 𝓝[>] (0:ℝ), IntervalIntegrable (fun s=>g.density s θ) volume (D.left δ) (D.right δ))
    (finite : Tendsto (g.sliceRen D b d θ) (𝓝[>] 0) (𝓝 area)) :
    2*(finiteHalfArea a+waistCharge a*(w-halfWidth a))≤area := by
  obtain ⟨J,K⟩ := physical_angular_counter_agree A UV E
  have r := (finite.sub J).sub K
  simp only [sub_zero] at r
  obtain ⟨G,l,h,z⟩ := UV
  have L := ((z.const_mul (waistCharge a)).add ((end_support_limit A).comp l)).add ((end_support_limit A).comp h)
  have M := le_of_tendsto_of_tendsto L r (by
    filter_upwards [G,integrableCut] with δ gδ jδ
    have F := fiber_calibration A D gδ jδ
    change _≤g.sliceRen D b d θ δ-(angleCounter a (D.leftAngle δ)-exp b/δ)-(angleCounter a (D.rightAngle δ)-exp d/δ)
    unfold AngleGraph.sliceRen; dsimp only [Function.comp_apply]; rw [add_div]; linarith only [F])
  linarith

#print axioms chart_derivatives
#print axioms physical_fiber_barrier
end AdS4CFT3.AnnularRT
