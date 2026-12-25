import AdS4CFT3.AnnularEWChartStokes

/-!
# Winding, patch edges, and free attachment to an annular tube

At a free boundary curve outside the throat cylinder the regular
one-form reduces to a constant times dφ. The identity follows from
actual derivatives of the projected Cartesian coordinates and holds
even if φ reverses repeatedly or the curve changes its radial depth.
We keep seam orientation separate from its physical parametrization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge

structure PlaneTrace where
  X : ℝ→ℝ
  Y : ℝ→ℝ

def PlaneTrace.p (f : PlaneTrace) (s : ℝ) := f.X s^2+f.Y s^2
def PlaneTrace.moment (f : PlaneTrace) (s : ℝ) := f.X s*deriv f.Y s-f.Y s*deriv f.X s
def PlaneTrace.lineIntegral (f : PlaneTrace) (n : ℕ) (c : ℝ) :=
  ∫s in (0:ℝ)..1,gateA n (f.p s/c)*f.moment s

inductive Face where | bottom | right | top | left
  deriving DecidableEq

def Face.line : Face→ℝ→ChartPlane
  | .bottom,s=>(s,0)
  | .right,s=>(1,s)
  | .top,s=>(s,1)
  | .left,s=>(0,s)
def Face.forward : Face→ChartPlane
  | .bottom | .top => eS
  | .right | .left => eT

theorem Face.line_d (d : Face) (s : ℝ) : HasDerivAt d.line d.forward s := by
  cases d with
  | bottom => exact (hasDerivAt_id' s).prodMk (hasDerivAt_const s 0)
  | right => exact (hasDerivAt_const s 1).prodMk (hasDerivAt_id' s)
  | top => exact (hasDerivAt_id' s).prodMk (hasDerivAt_const s 1)
  | left => exact (hasDerivAt_const s 0).prodMk (hasDerivAt_id' s)

def AreaChart.trace (F : AreaChart) (d : Face) : PlaneTrace :=
  ⟨fun s=>F.X (d.line s),fun s=>F.Y (d.line s)⟩

theorem AreaChart.true_trace_integral (F : AreaChart) (d : Face) (n : ℕ) (c : ℝ) :
    (F.trace d).lineIntegral n c=∫s in (0:ℝ)..1,F.form n c d.forward (d.line s) := by
  unfold PlaneTrace.lineIntegral; apply intervalIntegral.integral_congr
  intro s _
  have X := ((F.regularX.differentiable (by decide) (d.line s)).hasFDerivAt.comp_hasDerivAt s (d.line_d s)).deriv
  have Y := ((F.regularY.differentiable (by decide) (d.line s)).hasFDerivAt.comp_hasDerivAt s (d.line_d s)).deriv
  change _*(F.X (d.line s)*deriv (F.Y ∘ d.line) s-F.Y (d.line s)*deriv (F.X ∘ d.line) s)=_
  rw [X,Y]; rfl

structure OutsideArc (c : ℝ) where
  radius : ℝ→ℝ
  angle : ℝ→ℝ
  regularR : ContDiff ℝ 1 radius
  regularAngle : ContDiff ℝ 1 angle
  outside : ∀s∈Icc (0:ℝ) 1,c≤radius s^2

def OutsideArc.trace {c : ℝ} (g : OutsideArc c) : PlaneTrace :=
  ⟨fun s=>g.radius s*cos (g.angle s),fun s=>g.radius s*sin (g.angle s)⟩

def OutsideArc.turn {c : ℝ} (g : OutsideArc c) := g.angle 1-g.angle 0

theorem OutsideArc.trace_radius {c : ℝ} (g : OutsideArc c) (s : ℝ) : g.trace.p s=(g.radius s)^2 := by
  unfold PlaneTrace.p trace
  dsimp
  linear_combination (norm:=ring_nf) (g.radius s)^2*(sin_sq_add_cos_sq (g.angle s))

theorem OutsideArc.trace_moment {c : ℝ} (g : OutsideArc c) (s : ℝ) :
    g.trace.moment s=g.radius s^2*deriv g.angle s := by
  have R := (g.regularR.differentiable (by decide) s).hasDerivAt
  have U := (g.regularAngle.differentiable (by decide) s).hasDerivAt
  have X := (R.fun_mul U.cos).deriv
  have Y := (R.fun_mul U.sin).deriv
  unfold PlaneTrace.moment trace; dsimp only
  rw [X,Y]
  linear_combination (norm:=ring_nf) g.radius s^2*deriv g.angle s*(sin_sq_add_cos_sq (g.angle s))

theorem OutsideArc.actual_circulation {c : ℝ} (cp : 0<c) (g : OutsideArc c) (n : ℕ) :
    g.trace.lineIntegral n c=c*fluxFraction n*g.turn := by
  have G := g.regularAngle.continuous_deriv (by decide)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun s _=>(g.regularAngle.differentiable (by decide) s).hasDerivAt) (G.intervalIntegrable 0 1 (μ:=volume))
  unfold PlaneTrace.lineIntegral
  calc _ = ∫s in (0:ℝ)..1,(c*fluxFraction n)*deriv g.angle s := by
         apply intervalIntegral.integral_congr; intro s S
         rw [uIcc_of_le zero_le_one] at S
         change gateA n (g.trace.p s/c)*g.trace.moment s=(c*fluxFraction n)*deriv g.angle s
         rw [g.trace_radius,g.trace_moment,←mul_assoc,exterior_circulation n cp (g.outside s S)]
       _ = _ := by rw [intervalIntegral.integral_const_mul,H]; rfl

structure SignedTrace where
  positive : Bool
  path : PlaneTrace

def sense (positive : Bool) (v : ℝ) := if positive then v else -v
def SignedTrace.integral (g : SignedTrace) (n : ℕ) (c : ℝ) := sense g.positive (g.path.lineIntegral n c)
def SignedTrace.opposite (g : SignedTrace) : SignedTrace := ⟨!g.positive,g.path⟩

theorem SignedTrace.opposite_integral (g : SignedTrace) (n : ℕ) (c : ℝ) :
    g.opposite.integral n c= -g.integral n c := by cases g with | mk s p => cases s <;> simp [integral,opposite,sense]

def AreaChart.edges (F : AreaChart) : List SignedTrace :=
  [⟨true,F.trace .bottom⟩,⟨true,F.trace .right⟩,⟨false,F.trace .top⟩,⟨false,F.trace .left⟩]

theorem AreaChart.edge_circulation (F : AreaChart) (n : ℕ) (c : ℝ) :
    (F.edges.map (fun e=>e.integral n c)).sum=F.circulation n c := by
  simp only [edges,SignedTrace.integral,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    sense,ite_true,ite_false,Bool.false_eq_true,add_zero,F.true_trace_integral,Face.forward,Face.line,circulation]
  ring

#print axioms OutsideArc.actual_circulation
#print axioms AreaChart.edge_circulation
end AdS4CFT3.AnnularRT.Wedge
