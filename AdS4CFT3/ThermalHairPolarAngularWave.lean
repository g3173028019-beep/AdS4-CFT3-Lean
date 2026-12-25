import AdS4CFT3.ThermalHairPolarArealConstraints
import AdS4CFT3.ThermalHairPolarOrderedScalarEquation

/-!
# Areal angular-trace equation for the coupled longitudinal problem

In the trace-free orbit metric parametrization, D Kᵗ=−r J+r² z C/S
and D Kʳ=r S(H−2C)−r² S C′. Insert these into the actual angular
Einstein equation, eliminate the radial momentum constraint, and use
the background angular curvature equation. The force on C is then
D(λ+2)C, with the +2 belonging to K=−1; the trace still couples to
both H and the physical scalar u at finite hair.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

def angularTimeDensity (S : ℝ→ℝ) (J C : ℝ→ℂ) (z : ℂ) (r : ℝ) :=
  -(r:ℂ)*J r+(r:ℂ)^2*z/(S r:ℂ)*C r

def angularRadialDensity (S : ℝ→ℝ) (H C : ℝ→ℂ) (r : ℝ) :=
  (r:ℂ)*(S r:ℂ)*(H r-2*C r)-polarMomentum S C r

theorem upper_angular_density {d s r : ℝ} (dn : d≠0) (sn : s≠0) (z H J C Cp : ℂ) :
    (d:ℂ)*((r:ℂ)*(-J/(d:ℂ))-(r:ℂ)^2*(-((d:ℂ)*(s:ℂ))⁻¹)*z*C)=
      -(r:ℂ)*J+(r:ℂ)^2*z/(s:ℂ)*C ∧
    (d:ℂ)*((r:ℂ)*((s:ℂ)/(d:ℂ))*H-2*(r:ℂ)*((s:ℂ)/(d:ℂ))*C-
      (r:ℂ)^2*((s:ℂ)/(d:ℂ))*Cp)=
      (r:ℂ)*(s:ℂ)*(H-2*C)-(r:ℂ)^2*(s:ℂ)*Cp := by
  constructor <;> field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn] <;> ring

def rawAngular (D S : ℝ→ℝ) (H J C u : ℝ→ℂ) (z : ℂ) (coupling lam mult vp r : ℝ) :=
  z*angularTimeDensity S J C z r+deriv (angularRadialDensity S H C) r+
  (D r:ℂ)*((lam:ℂ)-2*(r:ℂ)^2*(mult:ℂ))*C r-2*(coupling:ℂ)*(D r:ℂ)*(r:ℂ)^2*(vp:ℂ)*u r

def reducedAngular (D S P : ℝ→ℝ) (H C u : ℝ→ℂ) (z : ℂ) (coupling lam vp r : ℝ) :=
  polarMomentum S C |> fun F=>deriv F r-
    (z^2*(r:ℂ)^2/(S r:ℂ)+(D r:ℂ)*((lam:ℂ)+2))*C r-
    (S r:ℂ)*(1-(r:ℂ)*((deriv D r : ℝ):ℂ)/(D r:ℂ))*H r+
    (2*(coupling:ℂ)*(D r:ℂ)*(r:ℂ)^2*(vp:ℂ)-4*(coupling:ℂ)*(r:ℂ)*(S r:ℂ)*(P r:ℂ))*u r

theorem eliminate_angular_jet {d s r p vp dp sp coupling lam mult : ℝ} (dn : d≠0)
    (z H J C Hp Cp u : ℂ)
    (con : densitySlope d s dp sp H Hp=(d:ℂ)*(z*J+2*(s:ℂ)*Cp+4*(coupling:ℂ)*(s:ℂ)*(p:ℂ)*u))
    (back : d*r^2*mult= -d-s-r*sp) :
    z*(-(r:ℂ)*J+(r:ℂ)^2*z/(s:ℂ)*C)+((s:ℂ)+(r:ℂ)*(sp:ℂ))*(H-2*C)+
      (r:ℂ)*(s:ℂ)*(Hp-2*Cp)+(d:ℂ)*((lam:ℂ)-2*(r:ℂ)^2*(mult:ℂ))*C-
      2*(coupling:ℂ)*(d:ℂ)*(r:ℂ)^2*(vp:ℂ)*u =
    (z^2*(r:ℂ)^2/(s:ℂ)+(d:ℂ)*((lam:ℂ)+2))*C+
      (s:ℂ)*(1-(r:ℂ)*(dp:ℂ)/(d:ℂ))*H-
    (2*(coupling:ℂ)*(d:ℂ)*(r:ℂ)^2*(vp:ℂ)-4*(coupling:ℂ)*(r:ℂ)*(s:ℂ)*(p:ℂ))*u := by
  have b:(d:ℂ)*(r:ℂ)^2*(mult:ℂ)= -(d:ℂ)-(s:ℂ)-(r:ℂ)*(sp:ℂ):=by exact_mod_cast back
  unfold densitySlope at con
  linear_combination (norm := field_simp [Complex.ofReal_ne_zero.mpr dn] <;> ring)
    (r:ℂ)/(d:ℂ)*con-2*C*b

theorem reduced_angular_from_full {R coupling lam r mult vp : ℝ} {D S P : ℝ→ℝ}
    {H J C u : ℝ→ℂ} {z : ℂ} (M : MomentumConstraints R coupling D S P z H J C u) (e : R<r)
    (dn : D r≠0) (d : DifferentiableAt ℝ D r) (s : DifferentiableAt ℝ S r) (h : DifferentiableAt ℝ H r)
    (c : DifferentiableAt ℝ C r) (mom : DifferentiableAt ℝ (polarMomentum S C) r)
    (back : D r*r^2*mult= -D r-S r-r*deriv S r) :
    rawAngular D S H J C u z coupling lam mult vp r= -reducedAngular D S P H C u z coupling lam vp r := by
  have sc:HasDerivAt (fun t : ℝ=>(S t:ℂ)) ((deriv S r : ℝ):ℂ) r:=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r s.hasDerivAt
  have rr:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id' r)
  have k:=(((rr.fun_mul sc).fun_mul (h.hasDerivAt.fun_sub (c.hasDerivAt.const_mul 2))).fun_sub mom.hasDerivAt).deriv
  have con:=(density_amplitude_jet d.hasDerivAt s.hasDerivAt h.hasDerivAt).unique (M.radial r e)
  have a:=eliminate_angular_jet (vp:=vp) (lam:=lam) dn z (H r) (J r) (C r)
    (deriv H r) (deriv C r) (u r) con back
  unfold rawAngular reducedAngular angularTimeDensity angularRadialDensity
  rw [k]; linear_combination a

#print axioms reduced_angular_from_full
end AdS4CFT3.Scalar.Thermal.Polar
