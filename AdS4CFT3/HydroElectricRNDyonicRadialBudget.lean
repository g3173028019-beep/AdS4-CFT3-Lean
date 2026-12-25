import AdS4CFT3.HydroElectricRNDyonicMagnetizationFlow
import AdS4CFT3.HydroElectricRNDyonicTransportWard
/-!
# Charged radial constraints and their two independent magnetic budgets

P denotes the uncharged Killing momentum, Q=P−A_t J the heat flux.
Although J and Q generally run, the combinations with the integrated
thermal sources are constants. Here the full radial profiles and the
finite boundary corrections are computed, not identified by a
horizon evaluation of nonconserved raw currents.
-/
noncomputable section
set_option maxHeartbeats 340000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Flow
open Stationary

def U1 (h n b r:ℝ):ℝ:=2*r+mass h n b/r^2-(n^2+b^2)/(2*r^3)
def U2 (h n b r:ℝ):ℝ:=2-2*mass h n b/r^3+3*(n^2+b^2)/(2*r^4)
def stokes (h n b r:ℝ):ℝ:=r^2*U1 h n b r-2*r*black h n b r-n*potential h n r
def ts (h n b:ℝ):ℝ:=temperature h n b*entropy h

theorem metric_jets {r:ℝ} (rp:0<r) (h n b:ℝ):
    HasDerivAt (black h n b) (U1 h n b r) r ∧ HasDerivAt (U1 h n b) (U2 h n b r) r:=by
  have I:=hasDerivAt_id' r
  refine ⟨(((I.fun_pow 2).fun_sub ((hasDerivAt_const r _).fun_div I rp.ne')).fun_add
    ((hasDerivAt_const r _).fun_div ((I.fun_pow 2).const_mul (4:ℝ)) (by positivity))).congr_deriv ?_,
    (((I.const_mul 2).fun_add ((hasDerivAt_const r _).fun_div (I.fun_pow 2) (by positivity))).fun_sub
      ((hasDerivAt_const r _).fun_div ((I.fun_pow 3).const_mul (2:ℝ)) (by positivity))).congr_deriv ?_⟩
  · unfold U1;field_simp [rp.ne'] <;>ring
  · unfold U2;field_simp [rp.ne'] <;>ring

theorem metric_cancellation {r:ℝ} (rp:0<r) (h n b:ℝ):
    r^2*U2 h n b r-2*black h n b r=(n^2+b^2)/r^2:=by
  unfold U2 black;field_simp [rp.ne'] <;>ring

theorem stokes_flow {h r:ℝ} (hp:0<h) (rp:0<r) (n b:ℝ):
    stokes h n b r=ts h n b+b^2*distance h r:=by
  unfold stokes ts temperature entropy U1 black mass potential distance
  field_simp [hp.ne',rp.ne',Real.pi_ne_zero] <;>ring

def J (h b:ℝ) (j Z:ℂ) (r:ℝ):ℂ:=j-(M h b r:ℂ)*rot Z
def P (h n b:ℝ) (q j E:ℂ) (r:ℝ):ℂ:=q+(distance h r:ℂ)*((n:ℂ)*j+(b:ℂ)*rot E)
def Q (h n b:ℝ) (q j E Z:ℂ) (r:ℝ):ℂ:=P h n b q j E r-(potential h n r:ℂ)*J h b j Z r

theorem contact_split (h n b:ℝ) (q j E Z:ℂ) (r:ℝ):
    Q h n b q j E Z r=q-(M h b r:ℂ)*rot E-2*(MQ h n b r:ℂ)*rot Z:=by
  unfold Q P J M MQ potential;push_cast;ring

theorem radial_derivatives {r:ℝ} (rp:0<r) (h n b:ℝ) (q j E Z:ℂ):
    HasDerivAt (J h b j Z) ((b/r^2:ℝ)*rot Z) r ∧
    HasDerivAt (P h n b q j E) (((n:ℂ)*J h b j Z r+(b:ℂ)*rot (E-(potential h n r:ℂ)*Z))/(r:ℂ)^2) r ∧
    HasDerivAt (Q h n b q j E Z) ((b/r^2:ℝ)*rot (E-2*(potential h n r:ℂ)*Z)) r:=by
  have F:=derived_contact rp h n b
  have D:HasDerivAt (distance h) (1/r^2) r:=by
    apply ((hasDerivAt_const r h⁻¹).fun_sub ((hasDerivAt_id' r).inv rp.ne')).congr_deriv;ring
  have d:HasDerivAt (J h b j Z) ((b/r^2:ℝ)*rot Z) r:=by
    apply ((hasDerivAt_const r j).fun_sub (F.2.1.ofReal_comp.mul_const (rot Z))).congr_deriv;push_cast;ring
  have p:HasDerivAt (P h n b q j E) (((n:ℂ)*J h b j Z r+(b:ℂ)*rot (E-(potential h n r:ℂ)*Z))/(r:ℂ)^2) r:=by
    apply ((hasDerivAt_const r q).fun_add (D.ofReal_comp.mul_const _)).congr_deriv
    unfold J M potential rot;push_cast;ring
  refine ⟨d,p,?_⟩
  rw [show Q h n b q j E Z=fun x=>q-(M h b x:ℂ)*rot E-2*(MQ h n b x:ℂ)*rot Z from funext (contact_split h n b q j E Z)]
  apply (((hasDerivAt_const r q).fun_sub (F.2.1.ofReal_comp.mul_const _)).fun_sub
    ((F.2.2.ofReal_comp.const_mul 2).mul_const _)).congr_deriv;unfold rot;push_cast;ring

theorem constraint_constant {h r:ℝ} (hp:0<h) (rp:0<r) (n b:ℝ) (j E Z:ℂ):
    (n:ℂ)*E+(stokes h n b r:ℂ)*Z+(b:ℂ)*rot (J h b j Z r)=
    (n:ℂ)*E+(ts h n b:ℂ)*Z+(b:ℂ)*rot j:=by
  rw [stokes_flow hp rp];unfold J M rot;push_cast
  linear_combination (norm:=ring) ((b:ℂ)^2*(distance h r:ℂ)*Z)*Complex.I_sq

theorem true_traces {h:ℝ} (hp:0<h) (n b:ℝ) (q j E Z:ℂ):
    J h b j Z h=j ∧ Q h n b q j E Z h=q ∧
    Tendsto (J h b j Z) atTop (𝓝 (j-(magnetization h b:ℂ)*rot Z)) ∧
    Tendsto (Q h n b q j E Z) atTop
      (𝓝 (q-(magnetization h b:ℂ)*rot E-2*(thermalM h n b:ℂ)*rot Z)):=by
  obtain ⟨_,m,v,_⟩:=boundary_contacts hp n b
  have m':=Complex.continuous_ofReal.continuousAt.tendsto.comp m
  have v':=Complex.continuous_ofReal.continuousAt.tendsto.comp v
  rw [show Q h n b q j E Z=fun x=>q-(M h b x:ℂ)*rot E-2*(MQ h n b x:ℂ)*rot Z from funext (contact_split h n b q j E Z)]
  refine ⟨?_,?_,tendsto_const_nhds.sub (m'.mul_const _),(tendsto_const_nhds.sub (m'.mul_const _)).sub ((v'.const_mul 2).mul_const _)⟩
  · simp [J,(anchors h n b).2.1]
  · simp [(anchors h n b).2.1,(anchors h n b).2.2]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Flow
