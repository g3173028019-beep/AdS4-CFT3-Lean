import AdS4CFT3.HydroElectricRNVectorBulkJets
/-!
# Independent Maxwell flux in the boundary-fixed EF frame

The pointwise spatial gauge used to simplify curvature is not the frame
in which the boundary electric current is measured. Restoring the original
ingoing metric and raising *both* field-strength indices gives the term
nH/r². It must not be dropped even for a pressure-preserving density source.
-/
noncomputable section
set_option maxHeartbeats 380000
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Flux
open AdS4CFT3.Graviton

def cov (r U H e:ℝ):Matrix I I ℝ:=
  !![0,1,0,0;1,-U,e*H,0;0,e*H,r^2,0;0,0,0,r^2]

def up (r U H e:ℝ):Matrix I I ℝ:=
  !![U+e^2*H^2/r^2,1,-e*H/r^2,0;1,0,0,0;-e*H/r^2,0,1/r^2,0;0,0,0,1/r^2]

theorem genuine_inverse {r:ℝ} (rn:r≠0) (U H e:ℝ) : up r U H e*cov r U H e=1 := by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [up,cov,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four] <;>field_simp [rn] <;>ring

theorem density (r U H e:ℝ) : (cov r U H e).det= -r^4 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Matrix.det_fin_three,Fin.sum_univ_four,cov,Matrix.submatrix_apply,Fin.succAbove];ring

def field (r n nx ap e:ℝ):Matrix I I ℝ:=
  !![0,n/r^2,e*ap,0;-n/r^2,0,e*nx/r,0;-e*ap,-e*nx/r,0,0;0,0,0,0]

def incoming (r U n nx H ap e:ℝ):ℝ:=
  let g:=up r U H e;let f:=field r n nx ap e
  Real.sqrt (-(cov r U H e).det)*∑i,∑j,g 0 i*g 2 j*f i j

theorem raised_flux {r:ℝ} (rp:0<r) (U n nx H ap e:ℝ):
    incoming r U n nx H ap e=e*(U*ap+n*H/r^2+nx/r) := by
  unfold incoming;rw [density,neg_neg,show r^4=(r^2)^2 by ring,Real.sqrt_sq (sq_nonneg r)]
  norm_num [up,field,Fin.sum_univ_four];field_simp [rp.ne'];ring

theorem maxwell_response {r:ℝ} (rp:0<r) (U n nx H ap:ℝ) :
    HasDerivAt (incoming r U n nx H ap) (U*ap+n*H/r^2+nx/r) 0 := by
  have J:HasDerivAt (fun e:ℝ=>e*(U*ap+n*H/r^2+nx/r)) (U*ap+n*H/r^2+nx/r) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const (U*ap+n*H/r^2+nx/r)
  apply J.congr_of_eventuallyEq
  filter_upwards with e;exact raised_flux rp U n nx H ap e

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Flux
