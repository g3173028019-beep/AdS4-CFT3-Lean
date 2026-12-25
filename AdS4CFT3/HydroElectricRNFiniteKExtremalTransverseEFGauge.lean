import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTransversePhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFActualLie
/-!
# Actual transverse extremal EF coordinate and shear gauge representative

In physical Fourier convention ω=i s, take the transverse
gauge generator ξʸ=i e^{s depth} h_xy/k. Its actual radial
derivative removes h_xy and the apparently singular 1/f term
from the radial shear component. The resulting invariant EF
metric readout is
  h_vy = ((f+su)Y−ufY')/k,   h_uy=(Y−uY')/k,
and the transverse Maxwell readout is A. These are derived
from the same true three-source Schwarzschild profile, not
postulated as an additional metric ansatz.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.Extremal

def axialEFGauge (k:ℝ) (s:ℂ) (X:ℝ→ℂ) (u:ℝ):ℂ:=
  I/(k:ℂ)*(inversePhase 3 s u*X u)
def axialEFGaugeSlope (k:ℝ) (s:ℂ) (X DX:ℝ→ℂ) (u:ℝ):ℂ:=
  I/(k:ℂ)*(inversePhase 3 s u*(DX u+s/(f 3 u:ℂ)*X u))
def axialEFVy (k:ℝ) (s:ℂ) (Y DY:ℝ→ℂ) (u:ℝ):ℂ:=
  (((f 3 u:ℂ)+s*(u:ℂ))*Y u-(u:ℂ)*(f 3 u:ℂ)*DY u)/(k:ℂ)
def axialEFUy (k:ℝ) (Y DY:ℝ→ℂ) (u:ℝ):ℂ:=
  (Y u-(u:ℂ)*DY u)/(k:ℂ)

lemma axialEFGauge_actualD {k:ℝ} {s:ℂ} {X DX:ℝ→ℂ} {u:ℝ}
    (U:u∈Ioo 0 1) (D:HasDerivAt X (DX u) u):
    HasDerivAt (axialEFGauge k s X) (axialEFGaugeSlope k s X DX u) u:=by
  apply (((ext_inversePhaseD (s:=s) ⟨U.1.le,U.2⟩).fun_mul D).const_mul (I/(k:ℂ))).congr_deriv
  unfold axialEFGaugeSlope
  ring

theorem axialEFGauge_equivalence {k:ℝ} {s X0:ℂ} {Y DY A DA:ℝ→ℂ}
    (hk:k≠0) {n:ℝ} (charge:n^2=12) (B:MixedEF 3 (k^2) (k*n) s Y DY A DA)
    {u:ℝ} (U:u∈Ioo 0 1):
    let YS:=fieldSch 3 s Y
    let P:=momSch 3 s Y DY
    let X:=spaceField 3 s X0 YS
    let T:=timeField 3 k s X0 YS P
    let r:=inversePhase 3 s u
    let ξ:=axialEFGauge k s X
    let ξd:=axialEFGaugeSlope k s X (spaceSlope 3 s YS) u
    HasDerivAt ξ ξd u∧
      r*X u+I*(k:ℂ)*ξ u=0∧
      r*T u+s*ξ u=axialEFVy k s Y DY u∧
      r*T u/(f 3 u:ℂ)+ξd=axialEFUy k Y DY u∧
      r*fieldSch 3 s A u=A u:=by
  let YS:=fieldSch 3 s Y
  let P:=momSch 3 s Y DY
  let X:=spaceField 3 s X0 YS
  let T:=timeField 3 k s X0 YS P
  let r:=inversePhase 3 s u
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have p0:phase 3 s u≠0:=Complex.exp_ne_zero _
  have D:=ext_spaceFieldD (s:=s) (X0:=X0) (ext_fieldSch_cont (s:=s) B.fieldC) U
  have G:=metric_invariant (a:=3) (s:=s) (X0:=X0) (Y:=YS) (P:=P) hk u
  refine ⟨axialEFGauge_actualD (k:=k) U D,?_,?_,?_,?_⟩
  · unfold axialEFGauge
    field_simp [k0]
    linear_combination (norm:=ring) (inversePhase 3 s u)*X u*I_sq
  · have E:r*T u+s*axialEFGauge k s X u=r*Z 3 YS P u/(k:ℂ):=by
      unfold axialEFGauge
      unfold ω at G
      field_simp [k0]
      linear_combination (norm:=ring) r*G
    rw [E]
    unfold Z YS P fieldSch momSch preMomentum r inversePhase axialEFVy
    push_cast
    field_simp [k0,p0] <;>ring
  · have E:r*T u/(f 3 u:ℂ)+axialEFGaugeSlope k s X (spaceSlope 3 s YS) u=
        r*Z 3 YS P u/((k:ℂ)*(f 3 u:ℂ))+
          I/(k:ℂ)*(r*spaceSlope 3 s YS u):=by
      unfold axialEFGaugeSlope
      unfold ω at G
      field_simp [k0,f0]
      linear_combination (norm:=ring) r*G
    rw [E]
    unfold Z YS P fieldSch momSch preMomentum r inversePhase axialEFUy spaceSlope ω
    push_cast
    field_simp [k0,f0,p0]
    linear_combination (norm:=ring) (u:ℂ)*s*Y u*I_sq
  · unfold inversePhase fieldSch
    field_simp [p0]

theorem axialEF_readout_continuous {K m k:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (hk:k≠0) (B:MixedEF 3 K m s Y DY A DA):
    ContinuousOn (axialEFVy k s Y DY) (Icc 0 1)∧
    ContinuousOn (axialEFUy k Y DY) (Icc 0 1)∧ContinuousOn A (Icc 0 1):=by
  have fC:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)) (Icc 0 1):=fun u _=>
    (fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  have uC:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Icc 0 1):=Complex.continuous_ofReal.continuousOn
  exact ⟨((((fC.add (uC.const_mul s)).mul B.fieldC).sub ((uC.mul fC).mul B.shearC)).div_const _),
    ((B.fieldC.sub (uC.mul B.shearC)).div_const _),B.photonC⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
