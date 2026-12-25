import AdS4CFT3.HydroElectricRNPlanarShearJet
/-!
# All spatial Einstein equations for both independent CFT₃ shear polarizations

The spatial velocity jet has arbitrary trace-free symmetric and
antisymmetric parts. Its off-diagonal Einstein--Maxwell projection
depends on the former and not the latter. Longitudinal and transverse
shear therefore have the same actual radial operator at finite charge;
the statement is not a postulated SO(2) identity for a response function.
-/
noncomputable section
set_option maxHeartbeats 1250000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Shear
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Ricci Constraint

def op (r U P D D₂:ℝ):ℝ:=r^2*U*D₂+(r^2*P+2*r*U)*D+2*r

theorem all_spatial_components {r U:ℝ} (rn:r≠0) (un:U≠0) (P B D D₂ s t w:ℝ) (i j:Plane):
    let g:=Base.metric r U P B;let h:=localized r U P D D₂ s t w
    inv g (coord i)*Off.linearRicci g h (coord i) (coord j)=
      -shear s t (coord i) (coord j)*op r U P D D₂/r^2 := by
  fin_cases i <;>fin_cases j <;>
    norm_num [Off.linearRicci,Off.linearDΓ,Off.linearΓ,Γ,Off.pertInvSlope,Off.baseInvSlope,
      di,lo,inv,Off.lowerH,Off.diffLowerH,Base.metric,radial,localized,gradients,coord,shear,spin,
      promoted,pulled,coefficient,Constraint.slope,shift,shiftSlope,dt,dtSlope,velocity,Source.tilt,Source.tiltSlope,
      op,Fin.sum_univ_four] <;>field_simp [rn,un] <;>ring

def field (r n mag w e:ℝ) (i j:I):ℝ:=
  let q (i j:I):ℝ:=if i=0 ∧ j=1 then n/r^2 else if i=2 ∧ j=3 then e*(mag+2*n*w/r) else 0
  q i j-q j i

def matter (r U P B n mag w e:ℝ) (i j:Plane):ℝ:=
  let g:=Base.metric r U P B;let f:=field r n mag w e
  let d:=fun a b=>∑k,inv g a*inv g k*f a k*f b k
  (d (coord i) (coord j)-(if i=j then (∑a,d a a)/4 else 0))/2

theorem magnetic_stress {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n mag w e:ℝ) (i j:Plane):
    matter r U P B n mag w e i j=(if i=j then
      n^2/(4*r^4)+e^2*(mag+2*n*w/r)^2/(4*r^4) else 0) := by
  fin_cases i <;>fin_cases j <;>
    norm_num [matter,field,coord,inv,Base.metric,radial,Fin.sum_univ_four] <;>field_simp [rn,un] <;>ring

theorem no_first_order_magnetic_stress {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n mag w:ℝ) (i j:Plane):
    HasDerivAt (fun e=>matter r U P B n mag w e i j) 0 0:=by
  by_cases ij:i=j
  · have d:HasDerivAt (fun e:ℝ=>n^2/(4*r^4)+e^2*(mag+2*n*w/r)^2/(4*r^4)) 0 0:=by
      apply (((((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const ((mag+2*n*w/r)^2)).div_const (4*r^4)).const_add _).congr_deriv;ring
    apply d.congr_of_eventuallyEq;filter_upwards with e;simpa only [if_pos ij] using magnetic_stress rn un P B n mag w e i j
  · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards with e;simpa only [if_neg ij] using magnetic_stress rn un P B n mag w e i j

def equation (r U P B D D₂ n mag s t w:ℝ) (i j:Plane) (e:ℝ):ℝ:=
  let g:=Base.metric r U P B;let l:=localized r U P D D₂ s t w
  inv g (coord i)*Off.ricci g l e (coord i) (coord j)+(if i=j then 3 else 0)-
    matter r U P B n mag w e i j

theorem both_polarizations {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (s t w mag:ℝ) (i j:Plane):
    let U:=Equation.background (q^2) h;let F:=Tensor.areal (q^2) h
    HasDerivAt (equation r (U r) (deriv U r) (deriv (deriv U) r)
      (deriv F r) (deriv (deriv F) r) (2*q*h^2) mag s t w i j) 0 0:=by
  dsimp only;let U:=Equation.background (q^2) h;let F:=Tensor.areal (q^2) h
  let P:=deriv U r;let B:=deriv (deriv U) r;let D:=deriv F r;let D₂:=deriv (deriv F) r
  let g:=Base.metric r (U r) P B;let l:=localized r (U r) P D D₂ s t w
  have rp:=hp.trans hr;have un:U r≠0:=(Equation.exterior_positive hot hp hr).ne'
  have M:=no_first_order_magnetic_stress rp.ne' un P B (2*q*h^2) mag w i j
  have R:=((Off.actual_offdiagonal g l (coord i) (coord j)).const_mul (inv g (coord i))).add_const (if i=j then 3 else 0)
  apply (R.fun_sub M).congr_deriv
  have E:op r (U r) P D D₂=0:=Equation.radial_jet_equation hot hp hr
  rw [show inv g (coord i)*Off.linearRicci g l (coord i) (coord j)=_ from all_spatial_components rp.ne' un P B D D₂ s t w i j,E];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Shear
