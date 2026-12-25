import AdS4CFT3.HydroElectricRNDyonicGenericAngle
import AdS4CFT3.HydroElectricRNDyonicOddBoundaryAdmittance
import AdS4CFT3.HydroElectricRNDyonicRadialVariationSolution
/-!
# Real magnetic charge angles do not hit the complex exceptional-slope condition

For the canonically normalized, fixed-total-charge RN branch the three
signs entering the physical Jacobian are determined from the radial
equation: U X<0, the antisymmetric value B₀<0, and F₀>0. Consequently
(c²+s² U X B₀/F₀)² is nonzero for *every real charge angle*, including
a pure magnetic state. This is local in k² and frequency. The audited
remaining interface identifies the analytic radial jets with the
global infalling family used for the boundary response.
-/
noncomputable section
open Complex Filter
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
namespace FullAngle
open Longitudinal Longitudinal.Collision Longitudinal.Orientation
open Longitudinal.MagneticCrossing

/-- Electric source choice αβ=−γ s with γ=Q²/μ²>0. The separately
derived transverse current is U=(π_y/a_y)/(−s), hence U X is γ times
the Schwarzschild slope. Conventions for electromagnetic units cancel. -/
theorem calibration {s:ℂ} (ns:s≠0) (γ slope:ℂ):
    (slope/(-s))*(-γ*s)=γ*slope:=by field_simp [ns] <;> ring

theorem positive_factor {γ x y z c s:ℝ} (gp:0<γ) (xn:x<0) (yn:y<0) (zp:0<z)
    (angle:c^2+s^2=1):
    0<c^2+s^2*(γ*x)*(y/z):=by
  have q:0<(γ*x)*(y/z):=mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg gp xn)
    (div_neg_of_neg_of_pos yn zp)
  by_cases sn:s=0
  · subst s;simp only [zero_pow (by decide : 2≠0),zero_mul,add_zero] at angle ⊢;linarith
  · exact add_pos_of_nonneg_of_pos (sq_nonneg c)
      (by simpa only [mul_assoc] using mul_pos (sq_pos_of_ne_zero sn) q)

theorem actual_scalar (c s γ:ℝ) (gp:0<γ) (angle:c^2+s^2=1):
    0<c^2+s^2*(γ*SeedMoment.actual.electricSlope)*
      (SeedMoment.actual.oddValue/SeedMoment.actual.oddRobin):=by
  obtain ⟨x,y,z⟩:=SeedMoment.physical_signs;exact positive_factor gp x y z angle

/-- The sign is verified independently with an actual, everywhere-regular
solution of the first spectral variation, not a passivity assumption in
the unphysical upper-half k plane. -/
theorem radial_certificate:
    ∃r:SeedMoment.Variation SeedMoment.actual,
      0<(r.momentum 0-SeedMoment.ratio 0*r.ψ 0)/SeedMoment.actual.φ 0 ∧
      (SeedMoment.ratio 0-SeedMoment.χ*
        (r.momentum 0*SeedMoment.actual.φ 0-
        (SeedMoment.ratio 0*SeedMoment.actual.φ 0)*r.ψ 0)/
        SeedMoment.actual.φ 0^2-SeedMoment.χ/2)<0:=by
  let r:=SeedMoment.solved_variation
  use r
  rw [r.boundary_moment,r.lab_slope]
  exact ⟨lt_of_lt_of_le (by norm_num) SeedMoment.actual.lower,SeedMoment.physical_signs.1⟩

structure CentralMatch (g:Chart) (p:Plane) (γ:ℝ):Prop where
  admittance : g.UX p=(γ:ℂ)*(SeedMoment.actual.electricSlope:ℂ)
  antisymmetricValue : g.B p=(SeedMoment.actual.oddValue:ℂ)
  antisymmetricRobin : g.F p=(SeedMoment.actual.oddRobin:ℂ)

theorem all_magnetic_angles {g:Chart} {p:Plane} {γ:ℝ} (gp:0<γ)
    (h:Regular g p) (zero:CentralMatch g p γ) {d:Plane≃L[ℂ]Plane}
    (base:HasStrictFDerivAt g.base (d:Plane→L[ℂ]Plane) p)
    (c s:ℝ) (angle:c^2+s^2=1):
    Nonempty (Normal (g.dyonic ((c:ℂ)^2) ((s:ℂ)^2)) p):=by
  apply generic_field h base
  rw [zero.admittance,zero.antisymmetricValue,zero.antisymmetricRobin]
  exact_mod_cast (actual_scalar c s γ gp angle).ne'

end FullAngle
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium

/-! ## A central match using radial amplitudes, rather than a Green function hypothesis -/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.FullAngle
open Longitudinal Longitudinal.Collision Longitudinal.Orientation
open Longitudinal.MagneticCrossing

def centralAxial (r:SeedMoment.Variation SeedMoment.actual):Traces where
  eta:=0
  A:=((SeedMoment.ratio 0*SeedMoment.actual.φ 0:ℝ):ℂ)
  B:=(r.momentum 0:ℂ)
  D:=(SeedMoment.actual.φ 0:ℂ)
  F:=(r.ψ 0:ℂ)

def centralFreq:ℝ:=SeedMoment.χ/2
def centralL:ℝ:= -SeedMoment.χ*SeedMoment.actual.φ 0+
  2*SeedMoment.χ*(∫u in (0:ℝ)..1,SeedMoment.actual.φ u)
def centralM:ℝ:= -(SeedMoment.χ)^2*SeedMoment.actual.φ 0

theorem antisymmetric_traces:
    -2*centralFreq+centralL/2=SeedMoment.actual.oddValue ∧
    centralM/2-centralFreq*(-2*centralFreq+centralL/2)=SeedMoment.actual.oddRobin:=by
  unfold centralFreq centralL centralM SeedMoment.Data.oddValue SeedMoment.Data.oddRobin
  constructor <;> ring

theorem axial_readout (r:SeedMoment.Variation SeedMoment.actual) (γ:ℝ):
    Odd.conductivity (centralAxial r) (SeedMoment.χ:ℂ) (centralFreq:ℂ)*
        (-(γ:ℂ)*(centralFreq:ℂ))=(γ:ℂ)*(SeedMoment.actual.electricSlope:ℂ):=by
  have v0:SeedMoment.actual.φ 0≠0:=(SeedMoment.actual.pos 0 (by norm_num)).ne'
  have f0:(centralFreq:ℂ)≠0:=by norm_num [centralFreq,SeedMoment.χ]
  have o:=(Odd.regular_centre
    ((SeedMoment.ratio 0*SeedMoment.actual.φ 0:ℝ):ℂ) (r.momentum 0:ℂ)
    (SeedMoment.actual.φ 0:ℂ) (r.ψ 0:ℂ) (SeedMoment.χ:ℂ) (centralFreq:ℂ)
    (Complex.ofReal_ne_zero.mpr v0) f0).2
  rw [show Odd.conductivity (centralAxial r) (SeedMoment.χ:ℂ) (centralFreq:ℂ)=_ from o,
    calibration f0]
  congr 1
  have e:=congrArg (fun x:ℝ=>(x:ℂ)) r.lab_slope
  push_cast at e ⊢
  have nq:=Complex.ofReal_ne_zero.mpr v0
  unfold centralFreq;push_cast;rw [←e];field_simp [nq] <;> ring

/-- A readout of the two RN radial master fields at the point supplies
only their ordinary boundary values and Schwarzschild/EF slopes; the
charge angle condition then holds without a sign, passivity, Fredholm
or determinant assumption at imaginary momentum. -/
theorem from_radial_amplitudes {g:Chart} {p:Plane} {γ:ℝ} (gp:0<γ)
    (r:SeedMoment.Variation SeedMoment.actual)
    (ux:g.UX p=Odd.conductivity (centralAxial r) (SeedMoment.χ:ℂ) (centralFreq:ℂ)*
      (-(γ:ℂ)*(centralFreq:ℂ)))
    (bv:g.B p=((-2*centralFreq+centralL/2:ℝ):ℂ))
    (rv:g.F p=((centralM/2-centralFreq*(-2*centralFreq+centralL/2):ℝ):ℂ))
    (h:Regular g p) {d:Plane≃L[ℂ]Plane}
    (base:HasStrictFDerivAt g.base (d:Plane→L[ℂ]Plane) p) (c s:ℝ)
    (orientation:c^2+s^2=1):
    Nonempty (Normal (g.dyonic ((c:ℂ)^2) ((s:ℂ)^2)) p):=by
  apply all_magnetic_angles gp h _ base c s orientation
  exact ⟨ux.trans (axial_readout r γ),
    bv.trans (congrArg (fun x:ℝ=>(x:ℂ)) antisymmetric_traces.1),
    rv.trans (congrArg (fun x:ℝ=>(x:ℂ)) antisymmetric_traces.2)⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.FullAngle

