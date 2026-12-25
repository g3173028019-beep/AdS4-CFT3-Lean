import AdS4CFT3.ThermalHairPolarDynamicBaldFullCurrentRobinExclusion
import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource

/-! # Exact physical unit-bald Weyl source determinant at positive real growth

The actual current physical problem at the unit massless
hyperbolic saddle has d=1, S=r²−1, Z=2r and vanishing
background scalar gradient/force. The verified full
five-cell bald exclusion therefore makes the actual
analytic incoming Robin determinant nonzero for every
positive real growth exponent, λ>0 and κ above the
homogeneous reference threshold.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
open AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced

def unitBaldPhysicalWeylProblem (γ lam μ:ℝ):PhysicalWeylProblem where
  R:=1
  g:=γ
  lam:=lam
  mu:=μ
  d:=fun _=>1
  s:=fun r=>r^2-1
  Z:=fun r=>2*r
  p:=fun _=>0
  b:=fun _=>0
  M:=fun _=> -(9/4)

theorem unit_bald_current_no_real_Robin
    {red flux:ℝ→ℝ} (Ref:UnitConstantBFReference red flux)
    {γ lam μ κ z:ℝ} (gp:0<γ) (lp:0<lam) (mp:0<μ) (zp:0<z)
    (kp:3*Real.log 2+Real.log μ≤κ):
    ¬RealRobinMode (unitBaldPhysicalWeylProblem γ lam μ) κ (z:ℂ):=by
  let P:=unitBaldPhysicalWeylProblem γ lam μ
  intro Mode
  obtain ⟨α,w,W,N⟩:=Mode
  obtain ⟨h,j,Metric⟩:=W.metric
  have d:realLift P.d=(fun _=>1):=by funext r;simp [realLift,P,unitBaldPhysicalWeylProblem]
  have s:realLift P.s=Bald.speed:=by funext r;simp [realLift,P,unitBaldPhysicalWeylProblem,Bald.speed,Bald.f]
  have Z:realLift P.Z=(fun r:ℝ=>2*(r:ℂ)):=by funext r;simp [realLift,P,unitBaldPhysicalWeylProblem]
  have p:realLift P.p=(fun _=>0):=by funext r;simp [realLift,P,unitBaldPhysicalWeylProblem]
  have b:realLift P.b=(fun _=>0):=by funext r;simp [realLift,P,unitBaldPhysicalWeylProblem]
  have M:realLift P.M=(fun _=> -(9/4:ℂ)):=by funext r;norm_num [realLift,P,unitBaldPhysicalWeylProblem]
  have E:=W.onShell
  change OnShell 1 (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) (realLift P.b) (realLift P.M) γ lam z w at E
  rw [d,s,Z,p,b,M] at E
  have I:=W.incoming
  change ∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) (realLift P.b)
    γ lam z w r i) (𝓝[>](1:ℝ)) (𝓝 0) at I
  rw [d,s,Z,p,b] at I
  have B:=W.BF
  change BFPacket (dynBFLog μ) dynBFWeight (realLift P.s) w α ((κ:ℂ)*α) at B
  rw [s] at B
  have H:=bald_current_full_real_growth_no_Robin Ref lp zp gp mp kp E I Metric B rfl
  obtain ⟨r,hr,n⟩:=N
  exact n (H r hr)

theorem unit_bald_actual_incoming_robin_det_nonzero_real
    {red flux:ℝ→ℝ} (Ref:UnitConstantBFReference red flux)
    {γ lam μ κ z:ℝ} (gp:0<γ) (lp:0<lam) (mp:0<μ) (zp:0<z)
    (kp:3*Real.log 2+Real.log μ≤κ)
    (B:WeylBackground (unitBaldPhysicalWeylProblem γ lam μ))
    (C:AnalyticIncomingSource (unitBaldPhysicalWeylProblem γ lam μ)):
    C.robinDet κ (z:ℂ)≠0:=by
  intro D
  exact unit_bald_current_no_real_Robin Ref gp lp mp zp kp
    ((C.robin_mode_iff B (by simpa using zp) κ).mpr D)

#print axioms unit_bald_actual_incoming_robin_det_nonzero_real
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

