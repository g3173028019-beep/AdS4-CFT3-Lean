import AdS4CFT3.HydroElectricRNStandardTensorEinstein
/-!
# Euclidean vacuum shear calibration and the RN ultraviolet comparison

For the scalar tensor profile normalized at the AdS boundary, the
Euclidean radial energy is (f H′²+k² H²/f)/z². The vacuum decaying
solution V=(1+kz)e⁻ᵏᶻ has canonical momentum P=−k²e⁻ᵏᶻ/z. Primal and
dual comparisons give the same term linear in 1−f, with nonnegative
quadratic errors of opposite signs. No frequency contour, absorption
spectral integral, or Lorentzian sum rule enters these inequalities.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def decay (k z:ℝ):ℝ:=Real.exp (-k*z)
def vac (k z:ℝ):ℝ:=(1+k*z)*decay k z
def vacD (k z:ℝ):ℝ:=-k^2*z*decay k z
def flux (k z:ℝ):ℝ:=-k^2*decay k z/z
def fluxD (k z:ℝ):ℝ:=k^2*vac k z/z^2
def energy (f k z y d:ℝ):ℝ:=(f*d^2+k^2*y^2/f)/z^2
def dual (f k z p d:ℝ):ℝ:=z^2*p^2/f+f*z^2*d^2/k^2

theorem vacuum_derivatives (k z:ℝ) (zp:0<z):
    HasDerivAt (vac k) (vacD k z) z ∧ HasDerivAt (flux k) (fluxD k z) z ∧
    vacD k z/z^2=flux k z := by
  have X:=hasDerivAt_id' z
  have E:HasDerivAt (decay k) (-k*decay k z) z:=by
    apply ((X.const_mul (-k)).exp).congr_deriv;unfold decay;ring
  refine ⟨?_,?_,?_⟩
  · apply (((X.const_mul k).const_add 1).fun_mul E).congr_deriv;unfold vacD;ring
  · apply ((E.const_mul (-k^2)).fun_div X zp.ne').congr_deriv;unfold fluxD vac
    field_simp [zp.ne'] <;>ring
  · unfold vacD flux;field_simp [zp.ne'] <;>ring

theorem vacuum_action_boundary {k z:ℝ} (zp:0<z):
    HasDerivAt (fun x=>flux k x*vac k x) (energy 1 k z (vac k z) (vacD k z)) z:=by
  obtain ⟨v,p,r⟩:=vacuum_derivatives k z zp
  apply (p.fun_mul v).congr_deriv;rw [←r];unfold energy fluxD;field_simp [zp.ne'] <;>ring

theorem completion {f k z:ℝ} (fp:0<f) (kp:0<k) (zp:0<z) (y d p q:ℝ):
    energy f k z y d+dual f k z p q-2*(p*d+q*y)=
      f/z^2*(d-z^2*p/f)^2+k^2/(f*z^2)*(y-f*z^2*q/k^2)^2 := by
  unfold energy dual;field_simp [fp.ne',kp.ne',zp.ne'] <;>ring

theorem lower_calibration {f k z:ℝ} (fp:0<f) (kp:0<k) (zp:0<z) (y d p q:ℝ):
    2*(p*d+q*y)-dual f k z p q≤energy f k z y d:=by
  have E:=completion fp kp zp y d p q
  have B:0≤f/z^2*(d-z^2*p/f)^2+k^2/(f*z^2)*(y-f*z^2*q/k^2)^2:=by positivity
  linarith only [E,B]

def linearTerm (a k z:ℝ):ℝ:=((1+a)*z-a*z^2)*k^2*(1+2*k*z)*Real.exp (-(2*k*z))
def upperGap (a k z:ℝ):ℝ:=
  let f:=Tensor.black a z
  (1-f)^2/(f*z^2)*k^2*(vac k z)^2
def lowerGap (a k z:ℝ):ℝ:=
  let f:=Tensor.black a z
  (1-f)^2/(f*z^2)*(vacD k z)^2

theorem source_sign (a k z:ℝ):
    (1-Tensor.black a z)*(k^2*(vac k z)^2-(vacD k z)^2)=z^2*linearTerm a k z := by
  have exp:(decay k z)^2=Real.exp (-(2*k*z)):=by
    unfold decay;rw [sq,←Real.exp_add];congr 1;ring
  unfold vac vacD linearTerm Tensor.black
  rw [show ((1+k*z)*decay k z)^2=(1+k*z)^2*(decay k z)^2 by ring,
    show (-k^2*z*decay k z)^2=k^4*z^2*(decay k z)^2 by ring,exp];ring

theorem two_vacuum_bounds {a k z:ℝ} (fp:0<Tensor.black a z) (kp:0<k) (zp:0<z):
    let f:=Tensor.black a z;let v:=vac k z;let d:=vacD k z
    energy f k z v d-energy 1 k z v d=linearTerm a k z+upperGap a k z ∧
    energy 1 k z v d-dual f k z (flux k z) (fluxD k z)=linearTerm a k z-lowerGap a k z:=by
  let f:=Tensor.black a z;let v:=vac k z;let d:=vacD k z
  have E:(1-f)*(k^2*v^2-d^2)=z^2*linearTerm a k z:=source_sign a k z
  have H:= (vacuum_derivatives k z zp).2.2
  have Y:flux k z=d/z^2:=H.symm
  dsimp only;rw [Y];change energy f k z v d-energy 1 k z v d=linearTerm a k z+upperGap a k z ∧
    energy 1 k z v d-dual f k z (d/z^2) (fluxD k z)=_
  change energy f k z v d-energy 1 k z v d=linearTerm a k z+(1-f)^2/(f*z^2)*k^2*v^2 ∧
    energy 1 k z v d-dual f k z (d/z^2) (k^2*v/z^2)=linearTerm a k z-(1-f)^2/(f*z^2)*d^2
  have hn:f≠0:=fp.ne'
  unfold energy dual;constructor <;>field_simp [hn,zp.ne',kp.ne'] <;>
    linear_combination (norm:=ring) f*E

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
