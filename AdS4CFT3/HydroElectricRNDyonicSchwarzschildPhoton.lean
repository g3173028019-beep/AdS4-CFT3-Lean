import AdS4CFT3.HydroElectricRNDyonicUVKomar
import AdS4CFT3.HydroElectricRNDyonicMaxwellDrive
/-!
# The regular ingoing solution gives the actual exterior Maxwell flux

On transformation back to Schwarzschild time the radial spatial metric
shift k/f must be kept. The photon also changes by τ(−E+Aζ). These
two terms are indispensable at finite B and T gradient. After raising
the actual bulk two-form, the DC Maxwell equation becomes a radial
balance with the time derivative of the electric density, not J'=0.
-/
noncomputable section
set_option maxHeartbeats 365000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC.UV
open Flow Stationary Membrane

def radialShift (h n b:ℝ) (v j E Z:ℂ) (u:ℝ):ℂ:=EF.metric h n b v j E Z u/(f h n b u:ℂ)
def photon (h n b:ℝ) (v j E Z:ℂ) (u:ℝ):ℂ:=
  EF.photon h n b v j E Z u+(tortoise h n b u:ℂ)*(-E+(n:ℂ)*u*Z)

theorem gauge_source {h:ℝ} (n b:ℝ) (v j E Z:ℂ):photon h n b v j E Z h⁻¹=0:=by
  simp [photon,EF.photon,RegularDC.fromUV_boundary,tortoise]

theorem frame_slope {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ)
    {u:ℝ} (hu:u∈Ioc 0 h⁻¹):
    HasDerivAt (photon h n b v j E Z)
      (deriv (EF.photon h n b v j E Z) u+(-E+(n:ℂ)*u*Z)/(f h n b u:ℂ)+(tortoise h n b u:ℂ)*n*Z) u:=by
  have d:HasDerivAt (fun w:ℝ=>(w:ℂ)) 1 u:=by simpa using (hasDerivAt_id' u).ofReal_comp
  have g:=(EF.photon_smooth hp hot v j E Z ⟨hu.1.le,hu.2⟩).differentiableAt.hasDerivAt
  have t:=(tortoise_derivative hp hot hu).ofReal_comp
  apply (g.fun_add (t.fun_mul ((((d.const_mul (n:ℂ)).mul_const Z)).const_add (-E)))).congr_deriv
  push_cast;ring

def coordinateFlux (h n b:ℝ) (v j E Z:ℂ) (u:ℝ):ℂ:=
  -(f h n b u:ℂ)*deriv (photon h n b v j E Z) u-(n:ℂ)*metric h n b v j E Z u-
    (f h n b u:ℂ)*b*rot (radialShift h n b v j E Z u)

theorem compact_maxwell {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v E Z:ℂ)
    {u:ℝ} (hu:u∈Ioc 0 h⁻¹):
    let j:=ohm n b E v
    coordinateFlux h n b v j E Z u=EF.current b j Z u:=by
  let j:=ohm n b E v
  have q:=EF.photon_ode hp hot v E Z ⟨hu.1.le,hu.2⟩
  have nz:(f h n b u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (mul_pos hu.1 (ell_pos hp hot ⟨hu.1.le,hu.2⟩)).ne'
  dsimp only;unfold coordinateFlux
  rw [(frame_slope hp hot v j E Z hu).deriv];unfold EF.numerator at q
  unfold metric radialShift rot;unfold rot at q
  dsimp only [j] at q ⊢
  linear_combination (norm:=field_simp [nz] <;>ring) -q

theorem exterior_dictionary {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r) (v E Z:ℂ):
    let u:=distance h r;let j:=ohm n b E v
    let H:=(r:ℂ)^2*metric h n b v j E Z u;let L:=radialShift h n b v j E Z u
    let X:=deriv (fun y=>photon h n b v j E Z (distance h y)) r
    DCMatter.flux r (black h n b r) n b H L X=EF.current b j Z u ∧
    HasDerivAt (fun y=>EF.current b j Z (distance h y)) ((b/r^2:ℝ)*rot Z) r:=by
  have rp:=hp.trans hr
  let u:=distance h r;let j:=ohm n b E v
  have I:u∈Ioc 0 h⁻¹:=⟨sub_pos.mpr (inv_strictAnti₀ hp hr),(coordinate_ends hp).2.2 r hr.le |>.2⟩
  have d:HasDerivAt (distance h) (1/r^2) r:=by
    apply ((hasDerivAt_id' r).inv rp.ne').const_sub _ |>.congr_deriv;ring
  have X:=((frame_slope hp hot v j E Z I).differentiableAt.hasDerivAt).scomp r d
  have f:=actual_lapse hp rp n b
  dsimp only;constructor
  · change HasDerivAt (fun y=>photon h n b v j E Z (distance h y)) _ r at X
    change DCMatter.flux r (black h n b r) n b ((r:ℂ)^2*metric h n b v j E Z u)
      (radialShift h n b v j E Z u) (deriv (fun y=>photon h n b v j E Z (distance h y)) r)=EF.current b j Z u
    rw [X.deriv,←compact_maxwell hp hot v E Z I,←f];unfold DCMatter.flux coordinateFlux
    dsimp only [j,u];simp only [Complex.real_smul];push_cast;field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;>ring
  · apply (((d.ofReal_comp.const_mul (b:ℂ)).mul_const (rot Z)).const_add j).congr_deriv
    push_cast;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC.UV
