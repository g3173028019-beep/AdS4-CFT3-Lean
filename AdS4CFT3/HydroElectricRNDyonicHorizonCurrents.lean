import AdS4CFT3.HydroElectricRNDyonicTransportWard
/-!
# Electric and Killing-heat fluxes at a regular dyonic future horizon

Use ingoing EF order (r,v,x,y). The inverse shift is δg^{ri}=u_i;
δF_vi=−E_i, F_xy=B, and F_rv=n/h². The free radial photon slopes
and regular mixed Killing one-form slopes are kept rather than set
to zero. Both disappear from the linear horizon readouts. This
calculation is local; it does not postulate their boundary values.
-/
noncomputable section
set_option maxHeartbeats 305000
open Real Set Filter
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Membrane

abbrev I4:=Fin 4
def pair (i j a b:I4):ℝ:=if i=a ∧ j=b then 1 else if i=b ∧ j=a then -1 else 0
def inverse (h e x y:ℝ) (i j:I4):ℝ:=
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 1 else
  if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then e*x else
  if (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) then e*y else
  if (i=2 ∧ j=2) ∨ (i=3 ∧ j=3) then 1/h^2 else 0
def em (h n b ex ey px py e:ℝ) (i j:I4):ℝ:=
  (n/h^2)*pair i j 0 1+b*pair i j 2 3+
    e*(-ex*pair i j 1 2-ey*pair i j 1 3+px*pair i j 0 2+py*pair i j 0 3)
def killingCurl (κ px py e:ℝ) (i j:I4):ℝ:=
  -κ*pair i j 0 1+e*(px*pair i j 0 2+py*pair i j 0 3)
def radialRaise (g F:I4→I4→ℝ) (i:I4):ℝ:=∑j:I4,∑k:I4,g 0 j*g i k*F j k
def electricFlux (h n b ex ey x y px py:ℝ) (i:I4) (e:ℝ):ℝ:=
  -h^2*radialRaise (inverse h e x y) (em h n b ex ey px py e) i
def heatFlux (h κ x y px py:ℝ) (i:I4) (e:ℝ):ℝ:=
  h^2*radialRaise (inverse h e x y) (killingCurl κ px py e) i

theorem cubic_flux (A B:ℝ):HasDerivAt (fun u:ℝ=>u*A+u^3*B) A 0:=by
  apply (((hasDerivAt_id' (0:ℝ)).mul_const A).fun_add (((hasDerivAt_id' (0:ℝ)).fun_pow 3).mul_const B)).congr_deriv
  ring

theorem electric_horizon {h:ℝ} (hp:0<h) (n b ex ey x y px py:ℝ):
    HasDerivAt (electricFlux h n b ex ey x y px py 2) (n*x+ex+b*y) 0 ∧
    HasDerivAt (electricFlux h n b ex ey x y px py 3) (n*y+ey-b*x) 0:=by
  have X (u:ℝ):electricFlux h n b ex ey x y px py 2 u=
      u*(n*x+ex+b*y)+u^3*(h^2*x*(x*px+y*py)):=by
    norm_num [electricFlux,radialRaise,inverse,em,pair,Fin.sum_univ_four];field_simp [hp.ne'] <;>ring
  have Y (u:ℝ):electricFlux h n b ex ey x y px py 3 u=
      u*(n*y+ey-b*x)+u^3*(h^2*y*(x*px+y*py)):=by
    norm_num [electricFlux,radialRaise,inverse,em,pair,Fin.sum_univ_four];field_simp [hp.ne'] <;>ring
  rw [funext X,funext Y];exact ⟨cubic_flux ..,cubic_flux ..⟩

theorem komar_horizon {h:ℝ} (hp:0<h) (n b x y px py:ℝ):
    let κ:=4*Real.pi*temperature h n b;let s:=entropy h
    HasDerivAt (heatFlux h κ x y px py 2) (temperature h n b*s*x) 0 ∧
    HasDerivAt (heatFlux h κ x y px py 3) (temperature h n b*s*y) 0:=by
  let κ:=4*Real.pi*temperature h n b
  have X (u:ℝ):heatFlux h κ x y px py 2 u=u*(h^2*κ*x)+u^3*(-h^2*x*(x*px+y*py)):=by
    norm_num [heatFlux,radialRaise,inverse,killingCurl,pair,Fin.sum_univ_four];ring
  have Y (u:ℝ):heatFlux h κ x y px py 3 u=u*(h^2*κ*y)+u^3*(-h^2*y*(x*px+y*py)):=by
    norm_num [heatFlux,radialRaise,inverse,killingCurl,pair,Fin.sum_univ_four];ring
  dsimp only;change HasDerivAt (heatFlux h κ x y px py 2) _ _ ∧ HasDerivAt (heatFlux h κ x y px py 3) _ _
  rw [funext X,funext Y];constructor <;>apply (cubic_flux ..).congr_deriv <;>unfold κ entropy <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Membrane
