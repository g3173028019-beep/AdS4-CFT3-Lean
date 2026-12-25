import AdS4CFT3.ThermalHairHomogeneousActualStaticCharge

/-!
# Complete actual static homogeneous reconstruction with arbitrary conserved J

Given the genuine inhomogeneous scalar Jacobi equation, the
arbitrary static thermal integration charge J fixes the areal
blackening perturbation algebraically. The lapse derivative
constraint, which still admits a boundary-time normalization
constant, closes the true angular Einstein tangent by
differentiating the conserved charge. The already checked
static scalar master equivalence then recovers the full
original static KG row. This restores exactly the independent
static Einstein integration charge omitted by the nonstatic
momentum reduction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

def staticArealBlackRebuild (γ J:ℂ) (d s p v:ℝ→ℂ) (r:ℝ):ℂ:=
  -2*γ*(r:ℂ)*black d s r*p r*v r-2*J/((r:ℂ)*d r)

theorem actual_static_charge_rebuild_readout
    {R:ℝ} {γ J:ℂ} {d s p b v:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) {r:ℝ} (hr:R<r):
    staticArealCharge γ d s p (staticArealBlackRebuild γ J d s p v) v r=J:=by
  unfold staticArealCharge staticArealBlackRebuild black backgroundMomentum
  field_simp [Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne',G.lapse_ne r hr]
  ring

theorem actual_static_rebuilt_black_differentiable
    {R:ℝ} {γ J:ℂ} {d s p b v:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) {r:ℝ} (hr:R<r)
    (V:DifferentiableAt ℝ v r):
    DifferentiableAt ℝ (staticArealBlackRebuild γ J d s p v) r:=by
  have I: DifferentiableAt ℝ (fun t:ℝ=>(t:ℂ)) r:=((hasDerivAt_id' r).ofReal_comp).differentiableAt
  have D:=(G.lapse r hr).differentiableAt
  have F:=black_differentiable G hr
  have P:=G.gradientDiff r hr
  have Fn:=(((differentiableAt_const (c:=-2*γ)).fun_mul I).fun_mul F).fun_mul P |>.fun_mul V
  have Dn:((r:ℂ)*d r)≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne') (G.lapse_ne r hr)
  exact Fn.sub ((differentiableAt_const (c:=2*J)).fun_div (I.fun_mul D) Dn)

theorem actual_static_angular_from_charge
    {R:ℝ} {γ J:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (V:∀r>R,HasDerivAt v (u r) r)
    (F:∀r>R,DifferentiableAt ℝ f r)
    (L:∀r>R,HasDerivAt ρ (2*γ*(r:ℂ)*p r*u r) r)
    (charge:∀r>R,staticArealCharge γ d s p f v r=J):
    ∀r>R,f r+(r:ℂ)*deriv f r+(r:ℂ)*f r*(deriv d r/d r)+
      (r:ℂ)*black d s r*deriv ρ r+2*γ*(r:ℂ)^2*b r*v r=0:=by
  intro r hr
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have D:HasDerivAt d (deriv d r) r:=(G.lapse r hr).differentiableAt.hasDerivAt
  have Q:=(((I.neg.fun_mul D).fun_mul (F r hr).hasDerivAt).div_const 2).sub
    (((G.KG r hr).fun_mul (V r hr)).const_mul γ)
  have zero:HasDerivAt (staticArealCharge γ d s p f v) 0 r:=
    (hasDerivAt_const r J).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact charge t ht)
  have e:=Q.unique zero
  simp only [Pi.neg_apply] at e
  rw [(L r hr).deriv]
  unfold black
  field_simp [G.lapse_ne r hr]
  linear_combination -2*e

theorem actual_static_forced_master_reconstruct
    {R:ℝ} {γ J:ℂ} {d s p b M ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (V:∀r>R,HasDerivAt v (u r) r)
    (L:∀r>R,HasDerivAt ρ (2*γ*(r:ℂ)*p r*u r) r)
    (K:staticArealForcedMaster R γ J d s p M v u):
    let f:=staticArealBlackRebuild γ J d s p v
    StaticArealConstraintRows R γ d s p b f ρ v u∧
      ActualLinearKGRow R γ 0 d s p b M f ρ v u∧
      ∀r>R,staticArealCharge γ d s p f v r=J:=by
  let f:=staticArealBlackRebuild γ J d s p v
  have diff(r:ℝ)(hr:R<r):DifferentiableAt ℝ f r:=
    actual_static_rebuilt_black_differentiable G hr (V r hr).differentiableAt
  have Jrow(r:ℝ)(hr:R<r):staticArealCharge γ d s p f v r=J:=
    actual_static_charge_rebuild_readout G hr
  have H:StaticArealConstraintRows R γ d s p b f ρ v u:=
    ⟨V,diff,L,actual_static_angular_from_charge G V diff L Jrow⟩
  exact ⟨H,(actual_static_forced_master_equivalence G H Jrow).mpr K,Jrow⟩

#print axioms actual_static_angular_from_charge
#print axioms actual_static_forced_master_reconstruct
end AdS4CFT3.Scalar.Thermal.Homogeneous
