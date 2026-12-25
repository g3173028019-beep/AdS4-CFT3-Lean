import AdS4CFT3.HydroElectricRNCombinedCurvature
import AdS4CFT3.HydroElectricRNFluidGravityBY
import AdS4CFT3.HydroElectricRNFluidGravityUniqueness
/-!
# The actual first-gradient mixed Einstein--Maxwell equation and its shear solution

The radial tensor coefficient of the nonextremal RN brane explicitly kills
the sourced metric variation, at every radius strictly outside the horizon.
The electric field is radial at the center of this trace-free, irrotational
velocity patch; the mixed spatial Maxwell stress thus has zero parameter
derivative. No radial ODE is supplied as a hypothesis of the residual theorem.
-/
noncomputable section
set_option maxHeartbeats 390000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Equation
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Tensor Ricci

def background (a h r:ℝ) := r^2*black a (h/r)

theorem background_smooth {r:ℝ} (rn:r≠0) (a h:ℝ) : DifferentiableAt ℝ (background a h) r := by
  unfold background black;fun_prop (disch := assumption)

theorem exterior_positive {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h<r) : 0<background a h r :=
  mul_pos (sq_pos_of_pos (hp.trans hr)) (black_positive hot
    ⟨(div_pos hp (hp.trans hr)).le,(div_lt_one (hp.trans hr)).mpr hr⟩)

theorem exterior_twice {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h<r) :
    DifferentiableAt ℝ (deriv (areal a h)) r := by
  have rp:=hp.trans hr;have slab:h/r∈Icc (0:ℝ) 1:=⟨(div_pos hp rp).le,(div_le_one rp).mpr hr.le⟩
  have u:DifferentiableAt ℝ (fun t:ℝ=>h/t) r := by fun_prop (disch := exact rp.ne')
  have k:DifferentiableAt ℝ (kernel a) (h/r) := by
    unfold kernel;apply DifferentiableAt.div (by fun_prop) _ (regularizer_positive hot slab).ne'
    unfold regularizer;fun_prop
  have d:DifferentiableAt ℝ (fun t:ℝ=> -kernel a (h/t)/t^2) r:=
    ((k.comp r u).neg).div (by fun_prop) (pow_ne_zero 2 rp.ne')
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht;exact (areal_derivative hot hp ht.le).deriv

theorem radial_jet_equation {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h<r) :
    let U:=background a h;let F:=areal a h
    r^2*U r*deriv (deriv F) r+(r^2*deriv U r+2*r*U r)*deriv F r+2*r=0 := by
  let U:=background a h;let F:=areal a h
  have DU:HasDerivAt U (deriv U r) r:=(background_smooth (hp.trans hr).ne' a h).hasDerivAt
  have DF:HasDerivAt (deriv F) (deriv (deriv F) r) r:=(exterior_twice hot hp hr).hasDerivAt
  have J:=((((hasDerivAt_id' r).fun_pow 2).fun_mul DU).fun_mul DF)
  have same:(fun t:ℝ=>t^2*U t*deriv F t)=flux a h:=by funext t;unfold U F background flux;ring
  rw [same] at J;have E:=J.unique (tensor_equation hot hp hr);dsimp only at E ⊢
  linear_combination (norm:=ring) E

/-- Field strength convention F_rt=E. Maxwell stress is evaluated with the
full diagonal inverse at the rest point, not only its background value. -/
def electricField (E:ℝ) (i j:I) := if i=0 ∧ j=1 then E else if i=1 ∧ j=0 then -E else 0
def maxwellSpatial (g:I→J) (E:ℝ) (i:I) :=
  (∑k,inv g i*inv g k*(electricField E i k)^2)-
    (∑k,∑l,inv g k*inv g l*(electricField E k l)^2)/4

theorem maxwell_value {r U:ℝ} (un:U≠0) (P B F D D₂ σ E e:ℝ) :
    maxwellSpatial (affine (Base.metric r U P B) (Base.channel r F D D₂ σ) e) E 2=E^2/2 := by
  norm_num [maxwellSpatial,electricField,inv,Base.metric,Base.channel,affine,radial,times,Fin.sum_univ_four]
  field_simp [un] <;> ring

def tensorFamily (a h σ E r e:ℝ) :=
  let U:=background a h;let F:=areal a h
  let g:=Base.metric r (U r) (deriv U r) (deriv (deriv U) r)
  let s:=Base.channel r (F r) (deriv F r) (deriv (deriv F) r) σ
  let w:=Source.jet r (U r) (deriv U r) σ
  Full.two g s w 2 (e,e)+3-maxwellSpatial (affine g s e) E 2/2

/-- Explicit solution of the tensor-channel linearized Einstein--Maxwell
equation including the first derivative of the promoted seed velocity.
The charge E only sets the common isotropic Maxwell stress. -/
theorem solved_mixed_einstein {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h<r) (σ E:ℝ) :
    HasDerivAt (tensorFamily a h σ E r) 0 0 := by
  let U:=background a h;let F:=areal a h;let un:U r≠0:=(exterior_positive hot hp hr).ne'
  let g:=Base.metric r (U r) (deriv U r) (deriv (deriv U) r)
  let s:=Base.channel r (F r) (deriv F r) (deriv (deriv F) r) σ
  let w:=Source.jet r (U r) (deriv U r) σ
  have M:HasDerivAt (fun e:ℝ=>maxwellSpatial (affine g s e) E 2) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (E^2/2)).congr_of_eventuallyEq
    filter_upwards with e;exact maxwell_value un _ _ _ _ _ _ _ e
  have T:=Full.actual_total (hp.trans hr).ne' un (deriv U r) (deriv (deriv U) r) (F r) (deriv F r) (deriv (deriv F) r) σ
  have z:=radial_jet_equation hot hp hr
  change r^2*U r*deriv (deriv F) r+(r^2*deriv U r+2*r*U r)*deriv F r+2*r=0 at z
  rw [z,mul_zero,zero_div] at T
  change HasDerivAt (fun e:ℝ=>Full.two g s w 2 (e,e)+3-maxwellSpatial (affine g s e) E 2/2) 0 0
  have t:HasDerivAt (fun e:ℝ=>Full.two g s w 2 (e,e)) 0 0:=T
  apply ((t.add_const 3).fun_sub (M.div_const 2)).congr_deriv;norm_num

end AdS4CFT3.Planar.Hydro.FluidGravity.Equation
