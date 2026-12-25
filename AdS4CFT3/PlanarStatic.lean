import AdS4CFT3.PlanarTransportMetric
/-! # The exact static charged mode and the associated planar thermodynamics
Finite-density transport must use the horizon-to-boundary normalized zero
mode, not an assumed evaluation of the neutral conductivity at the horizon. -/
noncomputable section
namespace AdS4CFT3.Planar.DC
open Real Filter Set
open scoped Topology
def b(a:ℝ):=4*a/(3*(1+a))
def zeroMode(a u:ℝ):=1-b a*u
def h(a:ℝ):=(3-a)/(3*(1+a))
lemma tip {a:ℝ}(ha:0≤a):zeroMode a 1=h a:=by unfold zeroMode b h;field_simp [show 1+a≠0 by linarith];ring
lemma bp {a:ℝ}(ha:0≤a):0≤b a:=by unfold b;positivity
lemma hp {a:ℝ}(ha:0≤a)(ht:a<3):0<h a:=div_pos (sub_pos.mpr ht) (by positivity)
lemma bound {a u:ℝ}(ha:0≤a)(hu:u≤1):h a≤zeroMode a u:=by
  rw [←tip ha];unfold zeroMode;nlinarith [mul_nonneg (bp ha) (sub_nonneg.mpr hu)]
lemma upper {a u:ℝ}(ha:0≤a)(hu:0≤u):zeroMode a u≤1:=by unfold zeroMode;linarith [mul_nonneg (bp ha) hu]
@[simp] lemma mode0(a:ℝ):zeroMode a 0=1:=by simp [zeroMode]
lemma zD(a u:ℝ):HasDerivAt (zeroMode a) (-b a) u:=by
  apply ((hasDerivAt_const u (1:ℝ)).fun_sub ((hasDerivAt_id' u).const_mul (b a))).congr_deriv;ring
theorem static {a:ℝ}(ha:0≤a)(u:ℝ):HasDerivAt (fun t=>f a t*deriv (zeroMode a) t) (4*a*u^2*zeroMode a u) u:=by
  have d:(fun t=>f a t*deriv (zeroMode a) t)=(fun t=>f a t*(-b a)):=by funext t;rw [(zD a t).deriv]
  rw [d];apply ((fD a u).mul_const (-b a)).congr_deriv
  unfold fp zeroMode b;field_simp [show 1+a≠0 by linarith];ring
def temp(a:ℝ):=(3-a)/(4*π)
def entropy:ℝ:=4*π
def energy(a:ℝ):=2*(1+a)
def pressure(a:ℝ):=1+a
def enthalpy(a:ℝ):=energy a+pressure a
theorem thermodynamics {a μ:ℝ}(ha:0≤a)(μD:μ^2=4*a):
    enthalpy a=entropy*temp a+μ^2 ∧ b a=μ^2/enthalpy a ∧ h a=entropy*temp a/enthalpy a:=by
  unfold enthalpy energy pressure entropy temp b h;rw [μD];have p:1+a≠0:=by linarith
  have e:2*(1+a)+(1+a)≠0:=by linarith
  constructor
  · field_simp [Real.pi_ne_zero] <;> ring
  · constructor <;> field_simp [p,e,Real.pi_ne_zero] <;> ring
/-- Nonsingular form of the charged EF wave operator after factoring the static mode.
This transformed unknown has bounded derivative at the simple horizon. -/
theorem reduced {a u:ℝ}(ha:0≤a)(ω B B₁ B₂:ℂ):
    let Z:ℂ:=zeroMode a u
    let Z₁:ℂ:= -b a
    Z*((f a u:ℂ)*(Z*B₂+2*Z₁*B₁)+(fp a u:ℂ)*(Z*B₁+Z₁*B)+2*Complex.I*ω*(Z*B₁+Z₁*B)-(4*a*u^2:ℝ)*Z*B)=
      (Z^2*(f a u:ℂ))*B₂+(2*Z*Z₁*(f a u:ℂ)+Z^2*(fp a u:ℂ))*B₁+
      2*Complex.I*ω*(Z^2*B₁+Z*Z₁*B):=by
  dsimp only
  have z:fp a u*(-b a)=4*a*u^2*zeroMode a u:=by
    unfold fp zeroMode b;field_simp [show 1+a≠0 by linarith];ring
  have c:(fp a u:ℂ)*(-(b a:ℂ))=(4*a*u^2:ℝ)*(zeroMode a u:ℂ):=by exact_mod_cast z
  linear_combination (norm:=ring) ((zeroMode a u:ℂ)*B)*c
end AdS4CFT3.Planar.DC
