import AdS4CFT3.AnnularRTAxisArms
import AdS4CFT3.AnnularRTCoareaJacobian

/-!
# Piecewise polar fibers across arbitrary regular sheet seams

A fiber chain glues the logarithmic radius and height at each seam; no
tangent matching is imposed. Its area is the sum of genuine Gram areas
of the chart pieces, not a signed integral in which extra folds could
cancel. The charged and radial supports telescope through any finite
number of chart changes, and also apply to chains ending on the axis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

structure FiberEnd where
  height : ℝ
  scale : ℝ

structure FiberArc (p q : FiberEnd) where
  c : MeridianCurve
  l : ℝ
  r : ℝ
  ordered : l≤r
  smooth : c.smoothOn (Icc l r)
  positive : ∀s∈Icc l r,c.height s∈Ioc (0:ℝ) 1
  interiorHeight : ∀s∈Ioo l r,c.height s<1
  startHeight : c.height l=p.height
  endHeight : c.height r=q.height
  startLog : c.logScale l=p.scale
  endLog : c.logScale r=q.scale
  heightAngle : ℝ→ℝ
  scaleAngle : ℝ→ℝ
  θ : ℝ
  gramIntegrable : IntervalIntegrable (fun s=>areaGram (polarPoint (c.height s) (c.logScale s) θ)
    (polarTangent (c.height s) (c.logScale s) θ (c.heightRate s) (c.scaleRate s) 0)
    (polarTangent (c.height s) (c.logScale s) θ (heightAngle s) (scaleAngle s) 1)) volume l r

def FiberArc.mass {p q : FiberEnd} (e : FiberArc p q) :=
  ∫s in e.l..e.r,areaGram (polarPoint (e.c.height s) (e.c.logScale s) e.θ)
    (polarTangent (e.c.height s) (e.c.logScale s) e.θ (e.c.heightRate s) (e.c.scaleRate s) 0)
    (polarTangent (e.c.height s) (e.c.logScale s) e.θ (e.heightAngle s) (e.scaleAngle s) 1)

theorem FiberArc.length_le_mass {p q : FiberEnd} (e : FiberArc p q) : (∫s in e.l..e.r,e.c.cost s)≤e.mass := by
  have C : ContinuousOn e.c.cost (uIcc e.l e.r) := by
    rw [uIcc_of_le e.ordered]; exact MeridianCurve.cost_cont e.smooth (fun s S=>(e.positive s S).1)
  apply intervalIntegral.integral_mono_on_of_le_Ioo e.ordered C.intervalIntegrable e.gramIntegrable
  intro s S; have I : e.c.height s∈Ioo (0:ℝ) 1 := ⟨(e.positive s (Ioo_subset_Icc_self S)).1,e.interiorHeight s S⟩
  rw [true_angle_area I]; exact angular_fiber_lower I _ _ _ _

theorem FiberArc.mass_nonneg {p q : FiberEnd} (e : FiberArc p q) : 0≤e.mass := by
  apply intervalIntegral.integral_nonneg e.ordered; intro s _
  exact sqrt_nonneg _

def vertexPotential (a σ : ℝ) (p : FiberEnd) := waistCharge a*p.scale+σ*chargePrimitive (waistCharge a) p.height

theorem FiberArc.charge_bound {p q : FiberEnd} (e : FiberArc p q) {a σ : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (fits : ∀s∈Icc e.l e.r,e.c.height s≤a) (sign : σ=1 ∨ σ= -1) :
    vertexPotential a σ q-vertexPotential a σ p≤e.mass := by
  have H := (charged_leg A e.ordered e.c e.smooth (fun s S=>⟨(e.positive s S).1,fits s S⟩) sign).trans e.length_le_mass
  rw [e.endLog,e.startLog,e.endHeight,e.startHeight] at H; unfold vertexPotential; linarith

theorem FiberArc.radial_bound {p q : FiberEnd} (e : FiberArc p q) : 1/p.height-1/q.height≤e.mass := by
  have H := (radial_arm_bound e.ordered e.c e.smooth e.positive).trans e.length_le_mass
  rw [e.startHeight,e.endHeight] at H; exact (le_abs_self _).trans H

inductive FiberChain : FiberEnd→FiberEnd→Type where
  | nil (p : FiberEnd) : FiberChain p p
  | cons {p q r : FiberEnd} (arc : FiberArc p q) (tail : FiberChain q r) : FiberChain p r

def FiberChain.mass {p q : FiberEnd} : FiberChain p q→ℝ
  | .nil _ => 0
  | .cons e tail => e.mass+tail.mass

def FiberChain.heightBound {p q : FiberEnd} (a : ℝ) : FiberChain p q→Prop
  | .nil _ => True
  | .cons e tail => (∀s∈Icc e.l e.r,e.c.height s≤a) ∧ tail.heightBound a

theorem FiberChain.mass_nonneg {p q : FiberEnd} (C : FiberChain p q) : 0≤C.mass := by
  induction C with
  | nil => exact le_rfl
  | cons e _ ih => exact add_nonneg e.mass_nonneg ih

theorem FiberChain.charge_bound {a σ : ℝ} (A : a∈Ioo (0:ℝ) 1) (s : σ=1 ∨ σ= -1) {p q : FiberEnd} (C : FiberChain p q)
    (H : C.heightBound a) : vertexPotential a σ q-vertexPotential a σ p≤C.mass := by
  induction C with
  | nil => simp [mass]
  | cons e c ih =>
    have x := e.charge_bound A H.1 s
    have y := ih H.2
    change _≤e.mass+c.mass; linarith

theorem FiberChain.radial_bound {p q : FiberEnd} (C : FiberChain p q) : 1/p.height-1/q.height≤C.mass := by
  induction C with
  | nil => simp [mass]
  | cons e c ih => change _≤e.mass+c.mass; linarith only [ih,e.radial_bound]

#print axioms FiberChain.charge_bound
#print axioms FiberChain.radial_bound
end AdS4CFT3.AnnularRT
