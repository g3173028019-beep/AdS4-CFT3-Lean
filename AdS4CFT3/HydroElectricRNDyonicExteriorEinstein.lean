import AdS4CFT3.HydroElectricRNDyonicSchwarzschildPhoton
import AdS4CFT3.HydroElectricRNDyonicEinsteinFlow
/-!
# Uplift of the compact Dirichlet solution to the actual mixed bulk equations

The physical Schwarzschild metric is H=r² k_S. Its Wronskian with the
true quartic blackening is precisely the uncharged momentum P. A second
ordinary derivative exists everywhere r>h and yields the two radial
Einstein equations with the same raised current as the Maxwell solution.
-/
noncomputable section
set_option maxHeartbeats 435000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Stationary Membrane Flow
namespace Uplift

def H (h n b:ℝ) (v j E Z:ℂ) (r:ℝ):ℂ:=(r:ℂ)^2*UV.metric h n b v j E Z (distance h r)
def rawP (h n b:ℝ) (v j E:ℂ) (r:ℝ):ℂ:=komar h n b v j E (distance h r)
def rawJ (h b:ℝ) (j Z:ℂ) (r:ℝ):ℂ:=EF.current b j Z (distance h r)

theorem chart {h r:ℝ} (hp:0<h) (hr:h<r):
    distance h r∈Ioo 0 h⁻¹ ∧ x h (distance h r)=r⁻¹ ∧
    HasDerivAt (distance h) (1/r^2) r:=by
  have rp:=hp.trans hr
  refine ⟨⟨sub_pos.mpr (inv_strictAnti₀ hp hr),sub_lt_self _ (inv_pos.mpr rp)⟩,by simp [x,distance],?_⟩
  apply ((hasDerivAt_id' r).inv rp.ne').const_sub _ |>.congr_deriv;ring

theorem lapse_dictionary {h r:ℝ} (hp:0<h) (rp:0<r) (n b:ℝ):
    U1 h n b r=2*r*f h n b (distance h r)+UV.lapseSlope h n b (distance h r):=by
  rw [quartic h n b _ hp.ne'];unfold UV.lapseSlope U1;unfold x distance Qn
  field_simp [rp.ne'] <;>ring

theorem physical_first_integral {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r) (E Z v:ℂ)
    (bal:balanced (entropy h) (temperature h n b) n b E Z v):
    let j:=ohm n b E v;let k:=H h n b v j E Z;let u:=distance h r
    DifferentiableAt ℝ k r ∧ (black h n b r:ℂ)*deriv k r-(U1 h n b r:ℂ)*k r=rawP h n b v j E r:=by
  let j:=ohm n b E v;let u:=distance h r
  obtain ⟨C,X,du⟩:=chart hp hr
  have rp:=hp.trans hr;have r0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have A:=UV.external_metric hp hot E Z v bal ⟨C.1,C.2.le⟩
  have V:HasDerivAt (fun y=>UV.metric h n b v j E Z (distance h y))
      ((1/r^2:ℝ) • deriv (UV.metric h n b v j E Z) u) r:=A.1.hasDerivAt.scomp r du
  have d:=(((hasDerivAt_id' r).ofReal_comp.fun_pow 2).fun_mul V)
  refine ⟨d.differentiableAt,?_⟩
  change HasDerivAt (H h n b v j E Z) _ r at d
  change _*deriv (H h n b v j E Z) r-_*(H h n b v j E Z r)=_
  rw [d.deriv,←actual_lapse hp rp,lapse_dictionary hp rp];unfold rawP H
  have W:=A.2;rw [X] at W;push_cast at W ⊢
  simp only [Complex.real_smul,Complex.ofReal_div, Complex.ofReal_pow,Complex.ofReal_one];dsimp only [u,j,id_eq] at W ⊢
  linear_combination (norm:=field_simp [r0] <;>ring) (r:ℂ)^2*W

theorem radial_P {h r:ℝ} (rp:0<r) (n b:ℝ) (v j E Z:ℂ):
    let A:=potential h n r
    HasDerivAt (rawP h n b v j E) (((n:ℂ)*rawJ h b j Z r+(b:ℂ)*rot (E-(A:ℂ)*Z))/(r:ℂ)^2) r:=by
  have d:HasDerivAt (distance h) (1/r^2) r:=by
    apply ((hasDerivAt_id' r).inv rp.ne').const_sub _ |>.congr_deriv;ring
  apply ((d.ofReal_comp.mul_const (drive n b j E)).const_add (kinetic h n b v)).congr_deriv
  simp only [rawJ,EF.current,potential,drive,rot];push_cast;ring

theorem second_order {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r) (E Z v:ℂ)
    (bal:balanced (entropy h) (temperature h n b) n b E Z v):
    let j:=ohm n b E v;let k:=H h n b v j E Z
    let rhs:=((n:ℂ)*rawJ h b j Z r+(b:ℂ)*rot (E-(potential h n r:ℂ)*Z))/(r:ℂ)^2
    HasDerivAt (deriv k) ((rhs+(U2 h n b r:ℂ)*k r)/(black h n b r:ℂ)) r:=by
  let j:=ohm n b E v;let k:=H h n b v j E Z
  let p:=rawP h n b v j E
  have pos {y:ℝ} (hy:h<y):0<black h n b y:=by
    have c:=(chart hp hy).1
    rw [←actual_lapse hp (hp.trans hy)];exact mul_pos (sq_pos_of_pos (hp.trans hy)) (mul_pos c.1 (ell_pos hp hot ⟨c.1.le,c.2.le⟩))
  have R:=Complex.ofReal_ne_zero.mpr (pos hr).ne'
  have rel {y:ℝ} (hy:h<y):deriv k y=(p y+(U1 h n b y:ℂ)*k y)/(black h n b y:ℂ):=by
    have W:=(physical_first_integral hp hot hy E Z v bal).2
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (pos hy).ne')).mpr
    linear_combination (norm:=ring) W
  have K:=(physical_first_integral hp hot hr E Z v bal).1.hasDerivAt
  have M:=metric_jets (hp.trans hr) h n b
  have P:=radial_P (h:=h) (hp.trans hr) n b v j E Z
  have d:=((P.fun_add (M.2.ofReal_comp.fun_mul K)).fun_div M.1.ofReal_comp R)
  apply (d.congr_of_eventuallyEq ?_).congr_deriv
  · field_simp [R];have W:=(physical_first_integral hp hot hr E Z v bal).2
    linear_combination (norm:=ring) (U1 h n b r:ℂ)*W
  · filter_upwards [Ioi_mem_nhds hr] with y hy using rel hy

theorem all_vector_equations {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r) (E Z v:ℂ)
    (bal:balanced (entropy h) (temperature h n b) n b E Z v):
    let j:=ohm n b E v;let k:=H h n b v j E Z;let u:=distance h r
    let X:=deriv (fun y=>UV.photon h n b v j E Z (distance h y)) r
    DCEinstein.solves h n b r (k r) (deriv k r) (deriv (deriv k) r)
      (UV.radialShift h n b v j E Z u) X E Z:=by
  let j:=ohm n b E v;let k:=H h n b v j E Z
  have rp:=hp.trans hr;have C:=(chart hp hr).1
  have pos:0<black h n b r:=by
    rw [←actual_lapse hp rp];exact mul_pos (sq_pos_of_pos rp) (mul_pos C.1 (ell_pos hp hot ⟨C.1.le,C.2.le⟩))
  have eq:=UV.exterior_dictionary hp hot hr v E Z
  let u:=distance h r
  let X:=deriv (fun y=>UV.photon h n b v j E Z (distance h y)) r
  let J0:=DCMatter.flux r (black h n b r) n b (k r) (UV.radialShift h n b v j E Z u) X
  have jj:J0=rawJ h b j Z r:=eq.1
  apply (DCEinstein.true_einstein_iff rp pos (k r) (deriv k r) (deriv (deriv k) r) (UV.radialShift h n b v j E Z u) X E Z).mpr
  change DCEinstein.momentum h n b r (k r) (deriv (deriv k) r) J0 E Z=0 ∧ DCEinstein.constraint h n b r J0 E Z=0
  rw [jj]
  constructor
  · unfold DCEinstein.momentum;rw [(second_order hp hot hr E Z v bal).deriv]
    dsimp only [k,j];field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr pos.ne'] <;>ring
  · unfold DCEinstein.constraint
    have Y:rawJ h b j Z r=Flow.J h b j Z r:=by unfold rawJ EF.current Flow.J M;push_cast;ring
    rw [Y,constraint_constant hp rp]
    unfold balanced at bal;unfold ts;push_cast;exact bal

end Uplift
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
