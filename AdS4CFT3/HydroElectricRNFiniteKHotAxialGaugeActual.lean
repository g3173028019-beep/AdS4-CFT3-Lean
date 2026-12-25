import AdS4CFT3.HydroElectricRNFiniteKHotAxialMixedC2
import AdS4CFT3.HydroElectricRNFiniteKMetricReconstruction
/-! Actual transverse nonextremal EF diffeomorphism: rephase the original genuine three-source Schwarzschild field and remove h_xy. Its true radial gauge derivative cancels the apparent f^{-1} singularity, producing precisely the same regular full covariant hot metric used in the combined dyonic solution. -/
noncomputable section
set_option maxHeartbeats 500000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat ExtremalAxial

def hotAxialGauge (a k:ℝ) (s:ℂ) (X:ℝ→ℂ) (u:ℝ):ℂ:=
  I/(k:ℂ)*(inversePhase a s u*X u)
def hotAxialGaugeSlope (a k:ℝ) (s:ℂ) (X DX:ℝ→ℂ) (u:ℝ):ℂ:=
  I/(k:ℂ)*(inversePhase a s u*(DX u+s/(f a u:ℂ)*X u))
lemma hotAxialGauge_actualD {a k:ℝ} {s:ℂ} {X DX:ℝ→ℂ} {u:ℝ}
    (ha:0≤a) (hot:a<3) (U:u∈Ioo 0 1) (D:HasDerivAt X (DX u) u):
    HasDerivAt (hotAxialGauge a k s X) (hotAxialGaugeSlope a k s X DX u) u:=by
  apply (((inversePhaseD (s:=s) ha hot ⟨U.1.le,U.2⟩).fun_mul D).const_mul (I/(k:ℂ))).congr_deriv
  unfold hotAxialGaugeSlope
  ring

theorem hotAxialGauge_equivalence {a k:ℝ} {s X0:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0) {n:ℝ} (charge:n^2=4*a) (B:MixedEF a (k^2) (k*n) s Y DY A DA)
    {u:ℝ} (U:u∈Ioo 0 1):
    let YS:=fieldSch a s Y
    let P:=momSch a s Y DY
    let X:=spaceField a s X0 YS
    let T:=timeField a k s X0 YS P
    let r:=inversePhase a s u
    let ξ:=hotAxialGauge a k s X
    let ξd:=hotAxialGaugeSlope a k s X (spaceSlope a s YS) u
    HasDerivAt ξ ξd u∧
      r*X u+I*(k:ℂ)*ξ u=0∧
      r*T u+s*ξ u=hotAxialVy a k s Y DY u∧
      r*T u/(f a u:ℂ)+ξd=axialEFUy k Y DY u∧
      r*fieldSch a s A u=A u:=by
  let YS:=fieldSch a s Y
  let P:=momSch a s Y DY
  let X:=spaceField a s X0 YS
  let T:=timeField a k s X0 YS P
  let r:=inversePhase a s u
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  have p0:phase a s u≠0:=Complex.exp_ne_zero _
  have D:=spaceFieldD (s:=s) (X0:=X0) ha hot (fieldSch_cont (s:=s) ha hot B.fieldC) U
  have G:=metric_invariant (a:=a) (s:=s) (X0:=X0) (Y:=YS) (P:=P) hk u
  refine ⟨hotAxialGauge_actualD (k:=k) ha hot U D,?_,?_,?_,?_⟩
  · unfold hotAxialGauge
    field_simp [k0]
    linear_combination (norm:=ring) (inversePhase a s u)*X u*I_sq
  · have E:r*T u+s*hotAxialGauge a k s X u=r*Z a YS P u/(k:ℂ):=by
      unfold hotAxialGauge
      unfold ω at G
      field_simp [k0]
      linear_combination (norm:=ring) r*G
    rw [E]
    unfold Z YS P fieldSch momSch preMomentum r inversePhase hotAxialVy
    push_cast
    field_simp [k0,p0] <;>ring
  · have E:r*T u/(f a u:ℂ)+hotAxialGaugeSlope a k s X (spaceSlope a s YS) u=
        r*Z a YS P u/((k:ℂ)*(f a u:ℂ))+
          I/(k:ℂ)*(r*spaceSlope a s YS u):=by
      unfold hotAxialGaugeSlope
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

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
