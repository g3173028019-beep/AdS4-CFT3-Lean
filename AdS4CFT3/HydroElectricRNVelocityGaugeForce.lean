import AdS4CFT3.HydroElectricRNMaxwellConstraint
import AdS4CFT3.HydroElectricRNRadialMatterWard
/-!
# The finite-radius electric force from the actual gauge-potential derivatives

A_t=-n/r in the local rest frame but A_x and A_y acquire gradients under a
boost. The finite-radius field is not just the applied electric source.
The chemical gradient and acceleration terms which canceled in the Einstein
constraint are precisely those from the differentiated RN gauge form.
-/
noncomputable section
set_option maxHeartbeats 210000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Constraint.Gauge
open Maxwell

def potential (r n dn ax ay:ℝ) (j:Bd) (s:ℝ) :=
  (n+s*dn)/r*down (unitVelocity (s*ax) (s*ay)) j

theorem potential_time (r n dn ax ay:ℝ) :
    HasDerivAt (potential r n dn ax ay 0) (-dn/r) 0 := by
  have N:HasDerivAt (fun s:ℝ=>n+s*dn) dn 0:=AdS4CFT3.Renyi.Shape.Tensor.lin .. 
  have U:= (velocity_time_deriv ax ay).const_mul (eps 0)
  apply ((N.div_const r).fun_mul U).congr_deriv;simp [unitVelocity,eps];ring

theorem potential_space (r n dn ax ay:ℝ) :
    HasDerivAt (potential r n dn ax ay 1) (n*ax/r) 0 ∧
      HasDerivAt (potential r n dn ax ay 2) (n*ay/r) 0 := by
  have N:HasDerivAt (fun s:ℝ=>n+s*dn) dn 0:=AdS4CFT3.Renyi.Shape.Tensor.lin ..
  constructor
  · apply (((N.div_const r).fun_mul (((hasDerivAt_id' (0:ℝ)).mul_const ax).const_mul (eps 1))).congr_deriv ?_)
    norm_num [eps];ring
  · apply (((N.div_const r).fun_mul (((hasDerivAt_id' (0:ℝ)).mul_const ay).const_mul (eps 2))).congr_deriv ?_)
    norm_num [eps];ring

theorem radial_field {r:ℝ} (rn:r≠0) (n:ℝ) :
    HasDerivAt (fun t:ℝ=> -n/t) (n/r^2) r := by
  apply ((hasDerivAt_const r (-n)).fun_div (hasDerivAt_id' r) rn).congr_deriv;ring

def along (r n:ℝ) (d:Data) (a:AdS4CFT3.Graviton.I) (j:Bd) :=
  potential r n (d.charge a) (d.vel a 2) (d.vel a 3) j

theorem two_electric_components (r n Ex Ey:ℝ) (d:Data) :
    deriv (along r n d 1 1) 0-deriv (along r n d 2 0) 0-Ex=Matter.chemicalElectric r n Ex d 2 ∧
    deriv (along r n d 1 2) 0-deriv (along r n d 3 0) 0-Ey=Matter.chemicalElectric r n Ey d 3 := by
  unfold along Matter.chemicalElectric
  rw [(potential_space ..).1.deriv,(potential_space ..).2.deriv,
    (potential_time ..).deriv,(potential_time ..).deriv]
  constructor <;> ring

theorem vorticity_field (r n b:ℝ) (d:Data) :
    deriv (along r n d 2 2) 0-deriv (along r n d 3 1) 0+b=
      n/r*(d.vel 2 3-d.vel 3 2)+b := by
  unfold along;rw [(potential_space ..).2.deriv,(potential_space ..).1.deriv];ring

/-- At a uniform seed, any differentiable first-gradient correction to the
current enters its divergence only at second order. e scales boundary
gradients, x is the local boundary coordinate. The statement differentiates
the actual current in x *before* extracting its gradient order in e. -/
theorem divergence_order {J C:ℝ→ℝ} {v c:ℝ}
    (A:HasDerivAt J v 0) (B:HasDerivAt C c 0) :
    HasDerivAt (fun e:ℝ=>deriv (fun x:ℝ=>J (e*x)+e*C (e*x)) 0) v 0 := by
  apply (Matter.polynomial v c).congr_of_eventuallyEq;filter_upwards with e
  have T:= (hasDerivAt_id' (0:ℝ)).const_mul e
  have H:HasDerivAt (fun x:ℝ=>e*x) e 0:=by simpa using T
  have JA:HasDerivAt (fun x:ℝ=>J (e*x)) (v*e) 0:=by
    exact A.comp_of_eq 0 H (mul_zero e).symm
  have CB:HasDerivAt (fun x:ℝ=>C (e*x)) (c*e) 0:=by
    exact B.comp_of_eq 0 H (mul_zero e).symm
  rw [(JA.fun_add (CB.const_mul e)).deriv];ring

/-- Applies even to the tangential-field contributions to the normal Maxwell
flux: no assumption that their values vanish is necessary. -/
theorem corrected_gauss_law {r:ℝ} (rn:r≠0) (U n:ℝ) (d:Data)
    (cT cX cY:ℝ→ℝ) (T:DifferentiableAt ℝ cT 0) (X:DifferentiableAt ℝ cX 0) (Y:DifferentiableAt ℝ cY 0) :
    let t:=localCurrent r U n (d.charge 1) (d.vel 1 2) (d.vel 1 3) 0
    let x:=localCurrent r U n (d.charge 2) (d.vel 2 2) (d.vel 2 3) 1
    let y:=localCurrent r U n (d.charge 3) (d.vel 3 2) (d.vel 3 3) 2
    HasDerivAt (fun e:ℝ=>deriv (fun s:ℝ=>t (e*s)+e*cT (e*s)) 0+
      deriv (fun s:ℝ=>x (e*s)+e*cX (e*s)) 0+deriv (fun s:ℝ=>y (e*s)+e*cY (e*s)) 0)
      (chargeLaw n d) 0 := by
  have a:=divergence_order (true_current_time rn U n (d.charge 1) (d.vel 1 2) (d.vel 1 3)) T.hasDerivAt
  have b:=divergence_order (true_current_space rn U n (d.charge 2) (d.vel 2 2) (d.vel 2 3)).1 X.hasDerivAt
  have c:=divergence_order (true_current_space rn U n (d.charge 3) (d.vel 3 2) (d.vel 3 3)).2 Y.hasDerivAt
  apply ((a.fun_add b).fun_add c).congr_deriv;unfold chargeLaw expansion;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Constraint.Gauge
