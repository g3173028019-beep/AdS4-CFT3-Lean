import AdS4CFT3.ThermalHairHomogeneousAngularConstraintClosure

/-!
# Actual exceptional static areal Einstein–KG tangent with thermal integration charge

The nonstatic momentum equation becomes identically zero at z=0;
one cannot simply continue f=-2gamma r F p v. Instead the true
angular Einstein tangent and lapse-gradient equation yield the
conserved charge

    J= -r D f/2 - gamma r² S p v,

i.e. D deltaM minus the scalar background momentum contribution.
The actual static scalar equation is the same Jacobi differential
operator as the nonstatic z=0 continuation, but with a genuine
inhomogeneous forcing 2J(r p)'. Both directions of reconstruction
hold without dividing by background scalar gradient or imposing
J=0. This is a direct bridge from the four-dimensional actual
time-dependent areal linearization to the independent static
thermodynamic variation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

structure StaticArealConstraintRows (R:ℝ) (γ:ℂ) (d s p b f ρ v u:ℝ→ℂ):Prop where
  scalar : ∀r>R,HasDerivAt v (u r) r
  blackDiff : ∀r>R,DifferentiableAt ℝ f r
  density : ∀r>R,HasDerivAt ρ (2*γ*(r:ℂ)*p r*u r) r
  angular : ∀r>R,f r+(r:ℂ)*deriv f r+(r:ℂ)*f r*(deriv d r/d r)+
    (r:ℂ)*black d s r*deriv ρ r+2*γ*(r:ℂ)^2*b r*v r=0

def staticArealCharge (γ:ℂ) (d s p f v:ℝ→ℂ) (r:ℝ):ℂ:=
  -(r:ℂ)*d r*f r/2-γ*(backgroundMomentum s p r*v r)

def staticArealHairSlope (p:ℝ→ℂ) (r:ℝ):ℂ:=(r:ℂ)*p r

def staticArealForcedMaster (R:ℝ) (γ J:ℂ) (d s p M v u:ℝ→ℂ):Prop:=
  ∀r>R,HasDerivAt (scalarMomentum s u)
    (masterLoad γ 0 d s p M v r+2*J*deriv (staticArealHairSlope p) r) r

theorem actual_static_charge_jet
    {R:ℝ} {γ:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (H:StaticArealConstraintRows R γ d s p b f ρ v u)
    {r:ℝ} (hr:R<r):
    HasDerivAt (staticArealCharge γ d s p f v) 0 r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have D:HasDerivAt d (deriv d r) r:=(G.lapse r hr).differentiableAt.hasDerivAt
  have J:=(((I.neg.fun_mul D).fun_mul (H.blackDiff r hr).hasDerivAt).div_const 2).sub
    (((G.KG r hr).fun_mul (H.scalar r hr)).const_mul γ)
  apply J.congr_deriv
  have A:=H.angular r hr
  rw [(H.density r hr).deriv] at A
  unfold black at A
  field_simp [G.lapse_ne r hr] at A
  simp only [Pi.neg_apply]
  linear_combination -A/2

theorem actual_static_charge_constant
    {R:ℝ} {γ:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (H:StaticArealConstraintRows R γ d s p b f ρ v u):
    ∃J:ℂ,∀r>R,staticArealCharge γ d s p f v r=J:=
  isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr=>(actual_static_charge_jet G H hr).differentiableAt.differentiableWithinAt)
    (fun r hr=>(actual_static_charge_jet G H hr).deriv)

theorem actual_static_charge_metric_readout
    {R:ℝ} {γ J:ℂ} {d s p b f v:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) {r:ℝ} (hr:R<r)
    (H:staticArealCharge γ d s p f v r=J):
    f r= -2*γ*(r:ℂ)*black d s r*p r*v r-2*J/((r:ℂ)*d r):=by
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
  unfold staticArealCharge backgroundMomentum at H
  unfold black
  field_simp [rn,G.lapse_ne r hr]
  linear_combination -2*H

theorem actual_static_KG_momentum_with_charge
    {R:ℝ} {γ J:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) {r:ℝ} (hr:R<r)
    (H:staticArealCharge γ d s p f v r=J):
    linearKGMomentum d s p f ρ u r=
      scalarMomentum s u r+backgroundMomentum s p r*ρ r-
        2*γ*backreaction s p r*v r-2*J*staticArealHairSlope p r:=by
  unfold linearKGMomentum scalarMomentum backgroundMomentum backreaction staticArealHairSlope
  rw [actual_static_charge_metric_readout G hr H]
  unfold black
  field_simp [Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne',G.lapse_ne r hr]
  ring

theorem actual_static_forced_master_equivalence
    {R:ℝ} {γ J:ℂ} {d s p b M f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (H:StaticArealConstraintRows R γ d s p b f ρ v u)
    (charge:∀r>R,staticArealCharge γ d s p f v r=J):
    ActualLinearKGRow R γ 0 d s p b M f ρ v u↔staticArealForcedMaster R γ J d s p M v u:=by
  have slopeDiff(r:ℝ)(hr:R<r):DifferentiableAt ℝ (staticArealHairSlope p) r:=by
    exact ((hasDerivAt_id' r).ofReal_comp.differentiableAt).fun_mul (G.gradientDiff r hr)
  have N:NonstaticConstraintRows R γ 0 d s p f ρ v u:=
    ⟨H.scalar,fun r hr=>by simp,H.density⟩
  have E(r:ℝ)(hr:R<r):HasDerivAt
      (fun t=>backgroundMomentum s p t*ρ t-2*γ*(backreaction s p t*v t)-
        2*J*staticArealHairSlope p t)
      ((r:ℂ)^2*d r*b r*ρ r-2*γ*deriv (backreaction s p) r*v r-
        2*J*deriv (staticArealHairSlope p) r) r:=by
    have Q:=actual_lapse_backreaction_derivative G N hr
    have V:HasDerivAt (staticArealHairSlope p) (deriv (staticArealHairSlope p) r) r:=(slopeDiff r hr).hasDerivAt
    exact Q.sub (V.const_mul (2*J))
  have eq(r:ℝ)(hr:R<r):linearKGMomentum d s p f ρ u=ᶠ[𝓝 r]
      (fun t=>scalarMomentum s u t+(backgroundMomentum s p t*ρ t-2*γ*(backreaction s p t*v t)-
        2*J*staticArealHairSlope p t)):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [actual_static_KG_momentum_with_charge G ht (charge t ht)]
    ring
  constructor
  · intro L r hr
    have K:=(L r hr).congr_of_eventuallyEq (eq r hr).symm
    apply ((K.fun_sub (E r hr)).congr_of_eventuallyEq (Eventually.of_forall (fun t=>by ring))).congr_deriv
    unfold masterLoad
    ring
  · intro L r hr
    apply (((L r hr).fun_add (E r hr)).congr_of_eventuallyEq (eq r hr)).congr_deriv
    unfold masterLoad
    ring

theorem actual_static_zero_charge_is_master_continuation
    {R:ℝ} {γ:ℂ} {d s p b M f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (H:StaticArealConstraintRows R γ d s p b f ρ v u)
    (charge:∀r>R,staticArealCharge γ d s p f v r=0):
    ActualLinearKGRow R γ 0 d s p b M f ρ v u↔HomogeneousMasterRow R γ 0 d s p M v u:=by
  simpa only [staticArealForcedMaster,HomogeneousMasterRow,zero_mul,mul_zero,add_zero] using
    actual_static_forced_master_equivalence G H charge

#print axioms actual_static_charge_constant
#print axioms actual_static_forced_master_equivalence
#print axioms actual_static_zero_charge_is_master_continuation
end AdS4CFT3.Scalar.Thermal.Homogeneous
