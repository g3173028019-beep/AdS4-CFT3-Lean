import AdS4CFT3.HydroElectricRNDyonicMaxwellDrive
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-!
# The actual metric volume in the stationary radial Maxwell flux

The covariant four-metric has both radial and temporal spatial shifts.
Its finite determinant contains quadratic and quartic terms, but no
linear term. Restoring its true volume in the raised two-form therefore
does not silently discard a term in the electric or thermal-force
linear response. The inverse shift used in the response also satisfies
the defining differentiated matrix-inverse identity componentwise.
-/
noncomputable section
set_option maxHeartbeats 450000
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCMaxwell
open DCGeometry Ricci AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

def cov (r U:ℝ) (H L:ℂ) (e:ℝ):Matrix I I ℝ:=
  !![U⁻¹,0,e*L.re,e*L.im;0,-U,e*H.re,e*H.im;e*L.re,e*H.re,r^2,0;e*L.im,e*H.im,0,r^2]
def quadraticVolume (r U:ℝ) (H L:ℂ):ℝ:=r^2*(U*Complex.normSq L-Complex.normSq H/U)
def quarticVolume (H L:ℂ):ℝ:=(H.re*L.im-H.im*L.re)^2

theorem determinant {U:ℝ} (up:0<U) (r:ℝ) (H L:ℂ) (e:ℝ):
    (cov r U H L e).det= -r^4+e^2*quadraticVolume r U H L+e^4*quarticVolume H L:=by
  rw [Matrix.det_succ_row_zero]
  norm_num [cov,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.sum_univ_four,quadraticVolume,quarticVolume,
    Complex.normSq_apply]
  field_simp [up.ne'] <;>ring

def volume (r U:ℝ) (H L:ℂ) (e:ℝ):ℝ:=Real.sqrt (-(cov r U H L e).det)

theorem true_volume {r U:ℝ} (rp:0<r) (up:0<U) (H L:ℂ):
    volume r U H L 0=r^2 ∧ HasDerivAt (volume r U H L) 0 0:=by
  let A:=quadraticVolume r U H L;let B:=quarticVolume H L
  let p:=fun e:ℝ=>r^4-e^2*A-e^4*B
  have shape:volume r U H L=fun e=>Real.sqrt (p e):=by
    funext e;unfold volume;rw [determinant up];congr 1;dsimp [p,A,B];ring
  rw [shape]
  have k:Real.sqrt (r^4)=r^2:=by rw [show r^4=(r^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have init:p 0=r^4:=by simp [p]
  have pp:p 0≠0:=init.trans_ne (pow_ne_zero _ rp.ne')
  have d:HasDerivAt p 0 0:=by
    apply (((((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const A).const_sub (r^4)).fun_sub
      (((hasDerivAt_id' (0:ℝ)).fun_pow 4).mul_const B)).congr_deriv;ring
  refine ⟨by change √(p 0)=r^2; rw [init,k],?_⟩
  exact ((Real.hasDerivAt_sqrt pp).comp 0 d).congr_deriv (by ring)

theorem inverse_identity {r U:ℝ} (rp:0<r) (up:0<U) (H L:ℂ) (i j:I):
    (∑k:I,G r U i k*cov r U H L 0 k j)=(if i=j then 1 else 0) ∧
    (∑k:I,(XG r U H L i k*cov r U H L 0 k j+G r U i k*(cov r U H L 1 k j-cov r U H L 0 k j)))=0:=by
  fin_cases i <;>fin_cases j <;>norm_num [G,XG,xy,cov,Fin.sum_univ_four] <;>
    field_simp [rp.ne',up.ne'] <;>ring

theorem density_variation {r U:ℝ} (rp:0<r) (up:0<U) (H L:ℂ) (n b:ℝ) (X T:ℂ) (a i:I):
    let g:=G r U;let dg:=XG r U H L;let f:=F r n b;let df:=XF X T
    HasDerivAt (fun e=>volume r U H L e/r^2*fluxDensity r g dg f df a i e) (tangent r g dg f df a i) 0:=by
  obtain ⟨V,D⟩:=true_volume rp up H L
  dsimp only;apply ((D.div_const (r^2)).fun_mul (true_variation ..)).congr_deriv
  rw [V];field_simp [rp.ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCMaxwell
