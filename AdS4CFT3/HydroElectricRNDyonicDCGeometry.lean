import AdS4CFT3.HydroElectricRNVelocityMetricJets
/-!
# True mixed curvature projections of the stationary thermal-gradient metric

At radius r the coordinate change xᵢ'=xᵢ+(Hᵢ(r)/r²)t, with an
independent radial spatial translation removing δg_ri, puts the
metric variation to zero at the basepoint. The surviving Schwarzschild
mixed field is Hᵢ(x)−Hᵢ(r)x²/r²−t U(x)ζᵢ. The time-radial mixed
derivative −U'ζ is essential: it provides the momentum constraint,
even when the radial perturbation itself is stationary.
-/
noncomputable section
set_option maxHeartbeats 670000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCGeometry
open Ricci AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

def xy (v:ℂ) (i:I):ℝ:=if i=2 then v.re else if i=3 then v.im else 0
def tx (v:ℂ) (i j:I):ℝ:=if i=1 then xy v j else if j=1 then xy v i else 0
def jet (r U P:ℝ) (H K L Z:ℂ):Off.H:=
  ⟨fun a i j=>if a=0 then tx K i j-2*tx H i j/r else if a=1 then -U*tx Z i j else 0,
   fun a c i j=>if a=0 ∧ c=0 then tx L i j-2*tx H i j/r^2 else
      if (a=0 ∧ c=1) ∨ (a=1 ∧ c=0) then -P*tx Z i j else 0⟩

theorem coordinate_jet {r:ℝ} (rp:0<r) (H K U D:ℝ→ℝ) {L P:ℝ}
    (dh:HasDerivAt H (K r) r) (dd:HasDerivAt K L r) (du:HasDerivAt U P r) (z:ℝ):
    let f:=fun t y=>H y-H r/r^2*y^2-t*U y*z
    f 0 r=0 ∧ HasDerivAt (f 0) (K r-2*H r/r) r ∧
    HasDerivAt (fun y=>K y-2*H r/r^2*y) (L-2*H r/r^2) r ∧
    (∀y:ℝ,HasDerivAt (fun t=>f t y) (-U y*z) 0) ∧
    HasDerivAt (fun y=>-U y*z) (-P*z) r:=by
  dsimp only
  refine ⟨by field_simp [rp.ne'] <;>ring,?_,?_,?_,du.neg.mul_const z⟩
  · simp only [zero_mul,sub_zero];apply (dh.fun_sub (((hasDerivAt_id' r).fun_pow 2).const_mul _)).congr_deriv
    field_simp [rp.ne'] <;>ring
  · apply (dd.fun_sub ((hasDerivAt_id' r).const_mul _)).congr_deriv;ring
  · intro y;apply ((hasDerivAt_const (0:ℝ) _).fun_sub (((hasDerivAt_id' (0:ℝ)).mul_const (U y)).mul_const z)).congr_deriv;ring

theorem both_projections {r U:ℝ} (rp:0<r) (up:0<U) (P D:ℝ) (H K L Z:ℂ)
    (i:I) (hi:i=2 ∨ i=3):
    let g:=Base.metric r U P D;let q:=jet r U P H K L Z
    inv g 1*Off.linearRicci g q 1 i=(xy L i-2*xy H i/r^2)/2 ∧
    inv g 0*Off.linearRicci g q 0 i=(P-2*U/r)*xy Z i/2:=by
  rcases hi with rfl|rfl <;>constructor <;>
    norm_num [Off.linearRicci,Off.linearDΓ,Off.linearΓ,Γ,Off.pertInvSlope,Off.baseInvSlope,
      di,lo,inv,Off.lowerH,Off.diffLowerH,Base.metric,radial,jet,tx,xy,Fin.sum_univ_four] <;>
    field_simp [rp.ne',up.ne'] <;>ring

theorem finite_coordinate_response {r U:ℝ} (rp:0<r) (up:0<U) (P D:ℝ) (H K L Z:ℂ)
    (i:I) (hi:i=2 ∨ i=3):
    let g:=Base.metric r U P D;let q:=jet r U P H K L Z
    HasDerivAt (fun e=>inv g 1*Off.ricci g q e 1 i) ((xy L i-2*xy H i/r^2)/2) 0 ∧
    HasDerivAt (fun e=>inv g 0*Off.ricci g q e 0 i) ((P-2*U/r)*xy Z i/2) 0:=by
  have E:=both_projections rp up P D H K L Z i hi
  exact ⟨((Off.actual_offdiagonal _ _ _ _).const_mul _).congr_deriv E.1,
    ((Off.actual_offdiagonal _ _ _ _).const_mul _).congr_deriv E.2⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCGeometry
