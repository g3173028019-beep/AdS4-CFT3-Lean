import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
/-! # Quantitative preconditioned closed-ball root certificate

A trial residual F at a center x, preconditioner B, radius r, and
contraction constant c<1 give an actual nearby zero if the
preconditioned Newton map T(y)=y-B(F(y)) is c-Lipschitz on the closed
ball and the center correction is at most (1-c)r. The complete-ball
fixed point is unique in the ball and its distance is bounded by
the measured center correction divided by 1-c. The derivative
version uses the actual preconditioned Fréchet derivative, bounded
on that ball. These are sufficient quantitative hypotheses on a
trial, not assumptions that an exact root already exists.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Metric Filter

section MetricRoot
variable {E:Type*}[NormedAddCommGroup E][CompleteSpace E]

def preconditionedLogNewtonStep(F B:E→E)(x:E):E:=x-B (F x)

theorem preconditioned_closed_ball_zero_certificate(F B:E→E)
    (B0:B 0=0)(BI:Function.Injective B)(x:E){r:ℝ}(r0:0≤r)
    {c:ℝ≥0}(c1:c<1)
    (Lip:LipschitzOnWith c (preconditionedLogNewtonStep F B) (closedBall x r))
    (D:‖B (F x)‖≤(1-(c:ℝ))*r):
    ∃y:E,y∈closedBall x r ∧ F y=0 ∧
      ‖y-x‖≤‖B (F x)‖/(1-(c:ℝ)) ∧
      ∀z∈closedBall x r,F z=0→z=y:=by
  let T:=preconditionedLogNewtonStep F B
  let S:=closedBall x r
  have hx:x∈S:=mem_closedBall_self r0
  have Tx:dist (T x) x=‖B (F x)‖:=by
    rw [dist_eq_norm]
    change ‖x-B (F x)-x‖=_
    rw [show x-B (F x)-x= -(B (F x)) by abel,norm_neg]
  have TM:MapsTo T S S:=by
    intro y hy
    change dist (T y) x≤r
    have Y:dist y x≤r:=hy
    calc
      _≤dist (T y) (T x)+dist (T x) x:=dist_triangle _ _ _
      _≤(c:ℝ)*dist y x+(1-(c:ℝ))*r:=
        add_le_add (Lip.dist_le_mul y hy x hx) (by rw [Tx]; exact D)
      _≤(c:ℝ)*r+(1-(c:ℝ))*r:=add_le_add_left (mul_le_mul_of_nonneg_left Y c.coe_nonneg) _
      _=r:=by ring
  have complete:IsComplete S:=isClosed_closedBall.isComplete
  have CL:ContractingWith c (TM.restrict T S S):=
    ⟨c1,(lipschitzOnWith_iff_restrict).mp Lip⟩
  obtain ⟨y,hy,fy,_,_⟩:=ContractingWith.exists_fixedPoint' complete TM CL hx (edist_ne_top _ _)
  have Fy:F y=0:=by
    apply BI
    rw [B0]
    change y-B (F y)=y at fy
    exact sub_eq_self.mp fy
  have fixedY:T y=y:=fy
  have hc:0<1-(c:ℝ):=sub_pos.mpr (by exact_mod_cast c1)
  have Bound:‖y-x‖≤‖B (F x)‖/(1-(c:ℝ)):=by
    have E:dist y x≤(c:ℝ)*dist y x+‖B (F x)‖:=by
      calc
        _=dist (T y) x:=by rw [fixedY]
        _≤dist (T y) (T x)+dist (T x) x:=dist_triangle _ _ _
        _≤_:=add_le_add (Lip.dist_le_mul y hy x hx) (by rw [Tx])
    rw [←dist_eq_norm,le_div_iff₀ hc]
    nlinarith
  refine ⟨y,hy,Fy,Bound,?_⟩
  intro z hz Fz
  have fixedZ:T z=z:=by simp [T,preconditionedLogNewtonStep,Fz,B0]
  have E:=Lip.dist_le_mul z hz y hy
  change dist (T z) (T y)≤(c:ℝ)*dist z y at E
  rw [fixedZ,fixedY] at E
  by_contra ne
  have P:0<dist z y:=dist_pos.mpr ne
  have H:0<(1-(c:ℝ))*dist z y:=mul_pos hc P
  nlinarith

end MetricRoot

section DerivativeRoot
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

theorem preconditioned_closed_ball_derivative_certificate(F:E→E)(B:E→L[ℂ]E)
    (BI:Function.Injective B)(x:E){r:ℝ}(r0:0≤r)
    {c:ℝ≥0}(c1:c<1)(D:‖B (F x)‖≤(1-(c:ℝ))*r)
    (F':E→(E→L[ℂ]E))
    (DF:∀y∈closedBall x r,HasFDerivAt F (F' y) y)
    (Q:∀y∈closedBall x r,‖ContinuousLinearMap.id ℂ E-B.comp (F' y)‖₊≤c):
    ∃y:E,y∈closedBall x r ∧ F y=0 ∧
      ‖y-x‖≤‖B (F x)‖/(1-(c:ℝ)) ∧
      ∀z∈closedBall x r,F z=0→z=y:=by
  have DT(y:E)(hy:y∈closedBall x r):
      HasFDerivWithinAt (preconditionedLogNewtonStep F B)
        (ContinuousLinearMap.id ℂ E-B.comp (F' y)) (closedBall x r) y:=
    ((hasFDerivAt_id y).sub (B.hasFDerivAt.comp y (DF y hy))).hasFDerivWithinAt
  have Lip:LipschitzOnWith c (preconditionedLogNewtonStep F B) (closedBall x r):=
    (convex_closedBall x r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le DT Q
  exact preconditioned_closed_ball_zero_certificate F B (map_zero B) BI x r0 c1 Lip D

end DerivativeRoot

#print axioms preconditioned_closed_ball_zero_certificate
#print axioms preconditioned_closed_ball_derivative_certificate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
