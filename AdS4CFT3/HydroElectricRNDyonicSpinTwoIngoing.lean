import AdS4CFT3.HydroElectricRNDyonicExteriorEinstein
/-!
# First variation of the regular ingoing shear wave at finite magnetic field

With z=iω the EF wave equation is (r² U H′)′−2 z r² H′−2 z r H=0.
For a unit boundary strain its regular first variation H=1+z ψ is
solved globally. The canonical ingoing flux is −h² z to first order.
This constructs the linearized-in-frequency solution, not a substitute
for controlling a frequency-dependent remainder of the full wave.
-/
noncomputable section
set_option maxHeartbeats 365000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Flow
namespace SpinTwo

def ef (r U p:ℝ) (z H R RR:ℂ):ℂ:=
  (r:ℂ)^2*U*RR+((2*r*U+r^2*p:ℝ)-2*z*r^2)*R-2*z*r*H
def schwarz (r U p:ℝ) (z H R RR:ℂ):ℂ:=
  (r:ℂ)^2*U*RR+(2*r*U+r^2*p:ℝ)*R-(r:ℂ)^2*z^2/(U:ℂ)*H

/-- The phase obeys phase′/phase=−z/U. With that actual lapse derivative,
no frequency-square term remains in the horizon-regular equation. -/
theorem ingoing_conjugation {U:ℝ} (up:U≠0) (r p:ℝ) (z H R RR phase:ℂ):
    schwarz r U p z (phase*H) (phase*(R-z/(U:ℂ)*H))
      (phase*(RR-2*z/(U:ℂ)*R+(z*p/(U:ℂ)^2+z^2/(U:ℂ)^2)*H))=phase*ef r U p z H R RR:=by
  unfold schwarz ef;push_cast;field_simp [Complex.ofReal_ne_zero.mpr up] <;>ring

def slope (h n b u:ℝ):ℂ:=((h+h^2*x h u)/ell h n b u:ℝ)
def profile (h n b:ℝ):ℝ→ℂ:=RegularDC.fromUV h⁻¹ (slope h n b)
def radial (h n b:ℝ) (r:ℝ):ℂ:=profile h n b (distance h r)

theorem slope_cont {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    ContinuousOn (slope h n b) (Icc 0 h⁻¹):=by
  intro u hu;apply ContinuousAt.continuousWithinAt
  have X:ContinuousAt (x h) u:=(continuousAt_id.const_sub _)
  have e:ContinuousAt (ell h n b) u:=(derivative_ell h n b u).continuousAt
  exact Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.add (continuousAt_const.mul X)).div e (ell_pos hp hot hu).ne')

theorem closed_solution {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {u:ℝ} (hu:u∈Icc 0 h⁻¹):
    HasDerivAt (profile h n b) (slope h n b u) u ∧
    (f h n b u:ℂ)*slope h n b u-1= -(h:ℂ)^2*(x h u:ℂ)^2:=by
  refine ⟨RegularDC.fromUV_deriv (inv_nonneg.mpr hp.le) (slope_cont hp hot) hu,?_⟩
  have N:=Complex.ofReal_ne_zero.mpr (ell_pos hp hot hu).ne'
  unfold f slope;push_cast;field_simp [N]
  unfold x;push_cast;field_simp [Complex.ofReal_ne_zero.mpr hp.ne'] <;>ring

theorem asymptotic_data {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    profile h n b h⁻¹=0 ∧ deriv (profile h n b) 0=(2*h/κ h n b:ℝ) ∧
    deriv (profile h n b) h⁻¹=1:=by
  obtain ⟨e,r,_⟩:=endpoint_lapse hp n b
  have z:0<h⁻¹:=inv_pos.mpr hp
  rw [(closed_solution hp hot ⟨le_rfl,z.le⟩).1.deriv,(closed_solution hp hot ⟨z.le,le_rfl⟩).1.deriv]
  refine ⟨RegularDC.fromUV_boundary ..,?_,?_⟩
  · unfold slope x;rw [e];push_cast;field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr (hot_bound hp hot).2.ne'] <;>ring
  · unfold slope x;rw [r];simp [hp.ne']

theorem physical_flux {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r):
    DifferentiableAt ℝ (radial h n b) r ∧
    (r:ℂ)^2*(black h n b r:ℂ)*deriv (radial h n b) r=(r:ℂ)^2-(h:ℂ)^2:=by
  obtain ⟨C,X,D⟩:=Uplift.chart hp hr;let u:=distance h r
  have rp:=hp.trans hr;obtain ⟨der,eq⟩:=closed_solution hp hot ⟨C.1.le,C.2.le⟩
  have R:=der.scomp r D
  change HasDerivAt (radial h n b) _ r at R
  refine ⟨R.differentiableAt,?_⟩;rw [R.deriv,←actual_lapse hp rp]
  rw [X] at eq;push_cast at eq ⊢;simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one]
  linear_combination (norm:=field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;>ring) (r:ℂ)^2*eq

theorem varied_wave_equation {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r):
    HasDerivAt (fun y:ℝ=>(y:ℂ)^2*black h n b y*deriv (radial h n b) y) (2*(r:ℂ)) r:=by
  have d:=(((hasDerivAt_id' r).ofReal_comp.fun_pow 2).sub_const ((h:ℂ)^2))
  apply (d.congr_of_eventuallyEq ?_).congr_deriv
  · simp
  · filter_upwards [Ioi_mem_nhds hr] with y hy using (physical_flux hp hot hy).2

def ansatz (h n b:ℝ) (z:ℂ) (r:ℝ):ℂ:=1+z*radial h n b r
def momentum (h n b:ℝ) (z:ℂ) (r:ℝ):ℂ:=
  (r:ℂ)^2*((black h n b r:ℂ)*deriv (ansatz h n b z) r-z*ansatz h n b z r)

theorem exact_jet_flux {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r) (z:ℂ):
    momentum h n b z r= -(h:ℂ)^2*z-(r:ℂ)^2*z^2*radial h n b r:=by
  obtain ⟨R,F⟩:=physical_flux hp hot hr
  have d:HasDerivAt (ansatz h n b z) (z*deriv (radial h n b) r) r:=(R.hasDerivAt.const_mul z).const_add 1
  unfold momentum;rw [d.deriv];unfold ansatz;linear_combination (norm:=ring) z*F

theorem viscosity_readout {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r):
    HasDerivAt (fun z:ℂ=>momentum h n b z r) (-(h:ℂ)^2) 0 ∧
      h^2/entropy h=1/(4*Real.pi):=by
  rw [funext (exact_jet_flux hp hot hr)];constructor
  · have d:=((hasDerivAt_id' (0:ℂ)).const_mul (-(h:ℂ)^2)).fun_sub
      ((((hasDerivAt_id' (0:ℂ)).fun_pow 2).const_mul ((r:ℂ)^2)).mul_const (radial h n b r))
    exact d.congr_deriv (by ring)
  · unfold entropy;field_simp [hp.ne',Real.pi_ne_zero]

end SpinTwo
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
