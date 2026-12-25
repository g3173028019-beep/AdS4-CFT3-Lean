import AdS4CFT3.ThermalHairPolarUVTimeWard

/-!
# Hamiltonian constraint for the trace on a radial-gauge cutoff

The lapse and size are not independent radial boundary data. This identity
uses the bulk diagonal Einstein equation, the scalar gradient and the
linearized spatial equation; no division by the temporal frequency is used.
Consequently it remains informative in the static longitudinal channel.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton
open scoped Topology

def traceCurvature (d s r z lam p k c e : ℂ) :=
  (lam*(z*k-d*s*p/(2*r^2))+2*z^2*c)/(d*s)+(lam+2)*(c+lam*e/2)/r^2

def traceSource (d s r lam γ slope potential dl z H J C V Vp : ℂ) :=
  (2*z^2/s+d*(lam+2)/r^2)*C-(lam*d/2-s*(1-r*dl))/r^2*H-
    z*J/r-(2*γ*d*potential-4*γ*s*slope/r)*V+2*γ*s*slope*Vp

set_option maxHeartbeats 750000 in
theorem radial_trace_algebra {r d s : ℂ} (rn : r≠0) (dn : d≠0) (sn : s≠0)
    (z lam γ v b dl f fp v' H J C V Cp Hp Vp ξ t L ξp tp Lp : ℂ)
    (ld : dl=γ*r*v^2)
    (geom : fp=2*(d+s)/(r^2*s)-2*γ*v^2-f*(f-dl))
    (kg : v'=d*b/s-(2/r+f-dl)*v) (ein : Hp=z*J/s+2*Cp+4*γ*v*V-f*H)
    (rad : ξp=H/2-(dl-f/2)*ξ) (clock : tp=z*ξ/s^2-J/s) (ang : Lp= -d*ξ/(s*r^2)) :
    let p:=H+f*ξ+2*z*t;let pp:=Hp+fp*ξ+f*ξp+2*z*tp
    let c:=C-ξ/r+lam*L/2;let cp:=Cp-ξp/r+ξ/r^2+lam*Lp/2
    let k:=d*s/r^2*t-z*L;let u:=V-v*ξ;let up:=Vp-v'*ξ-v*ξp
    (s/d)*(-pp/r+(f+2/r)*cp)-traceCurvature d s r z lam p k c (-L)-2*γ*((s/d)*v*up-b*u)=
      (s*f*Cp-traceSource d s r lam γ v b dl z H J C V Vp)/d := by
  dsimp only;rw [ein,geom,kg,rad,clock,ang,ld]
  unfold traceSource traceCurvature
  field_simp [rn,dn,sn] <;> ring

theorem scalar_second_jet {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (er : R<r) (PP : DifferentiableAt ℝ (deriv φ) r) :
    deriv (deriv φ) r=D r*qPotentialD g (φ r)/S r-
      (2/r+timeSlope D S r-deriv D r/D r)*deriv φ r := by
  have j:=(((hasDerivAt_id' r).fun_pow 2).fun_mul (A.speedSmooth r er).hasDerivAt).fun_mul PP.hasDerivAt
  have eq:=j.unique (A.kg r er)
  dsimp only [Nat.reduceSub,pow_one,mul_one] at eq
  have sec:deriv (deriv φ) r=(D r*r^2*qPotentialD g (φ r)-(2*r*S r+r^2*deriv S r)*deriv φ r)/(r^2*S r):=by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (A.radius.trans er).ne') (A.speed r er).ne')).mpr
    linear_combination eq
  rw [sec];unfold timeSlope qOrbitSlope
  field_simp [(A.radius.trans er).ne',(A.speed r er).ne',(A.lapse r er).ne'] <;> ring

theorem matter_field_jet {R : ℝ} {D S φ : ℝ→ℝ} {H ξ V : ℝ→ℂ} {h : ℂ} {r : ℝ}
    (er : R<r) (PP : DifferentiableAt ℝ (deriv φ) r) (X : RadialGauge R D S H ξ h)
    (v : DifferentiableAt ℝ V r) :
    deriv (gaugeMatterField φ ξ V) r=deriv V r-((deriv (deriv φ) r:ℝ):ℂ)*ξ r-
      ((deriv φ r:ℝ):ℂ)*deriv ξ r := by
  have q:=v.hasDerivAt.fun_sub (PP.hasDerivAt.ofReal_comp.fun_mul (X.jet r er).differentiableAt.hasDerivAt)
  change deriv (fun u=>V u-((deriv φ u:ℝ):ℂ)*ξ u) r=_
  rw [q.deriv];ring

#print axioms radial_trace_algebra
end AdS4CFT3.Scalar.Thermal.Polar.UV

