import AdS4CFT3.D4FluxM2TorusJacobiForm
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Sharp action extremum under fixed-boundary meridional variations

The rotation-reduced DBI+WZ Lagrangian is bounded above by an exact
one-form. On a compact oriented coordinate arc, assume only continuous
positions and velocities up to the endpoints and the actual velocity
equations in the open interval. A calibrated arc is a genuine global
maximizer among such competitors with the same endpoint primitive;
conversely equality forces the oriented BPS equation everywhere, not
merely almost everywhere. This is an extremum at fixed angular velocity
in the meridionally and axially symmetric ansatz, not a theorem about
all nonsymmetric fluctuations or the quantum membrane. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusStationarity
open Real Set Filter MeasureTheory
open D4FluxM2TorusCalibration
open D4FluxM2TorusNoether (action)
open D4FluxM2TorusJacobiForm (slack nonnegative action_deficit)
structure Arc (a b:ℝ) where
  r:ℝ→ℝ
  θ:ℝ→ℝ
  u:ℝ→ℝ
  v:ℝ→ℝ
  rc:ContinuousOn r (Icc a b)
  θc:ContinuousOn θ (Icc a b)
  uc:ContinuousOn u (Icc a b)
  vc:ContinuousOn v (Icc a b)
  rdot:∀t∈Ioo a b,HasDerivAt r (u t) t
  θdot:∀t∈Ioo a b,HasDerivAt θ (v t) t
variable {a b:ℝ}
def z (Q:Arc a b) (t:ℝ):ℝ:=Q.r t*cos (Q.θ t)
def zdot (Q:Arc a b) (t:ℝ):ℝ:=primitiveSlope (Q.r t) (Q.θ t) (Q.u t) (Q.v t)
def lag (w:ℝ) (Q:Arc a b) (t:ℝ):ℝ:=action (Q.r t) (Q.θ t) (Q.u t) (Q.v t) w (w+1/2) 0
def delta (w:ℝ) (Q:Arc a b) (t:ℝ):ℝ:=slack (Q.r t) (Q.θ t) (Q.u t) (Q.v t) w
def stationaryAction (w:ℝ) (Q:Arc a b):ℝ:=∫t:ℝ in a..b,lag w Q t
def endpoint (w:ℝ) (Q:Arc a b):ℝ:= -2*w*(z Q b-z Q a)
def calibrated (w:ℝ) (Q:Arc a b):Prop:=∀t∈Icc a b,
    defect (Q.r t) (Q.θ t) (Q.u t) (Q.v t) w=0 ∧ 0≤calibration (Q.r t) (Q.θ t) (Q.u t) (Q.v t) w
theorem zcont (Q:Arc a b):ContinuousOn (z Q) (Icc a b):=Q.rc.mul (continuous_cos.comp_continuousOn Q.θc)
theorem vcont (Q:Arc a b):ContinuousOn (zdot Q) (Icc a b):=
  (Q.uc.mul (continuous_cos.comp_continuousOn Q.θc)).sub ((Q.rc.mul Q.vc).mul (continuous_sin.comp_continuousOn Q.θc))
theorem deficit_cont (w:ℝ) (Q:Arc a b):ContinuousOn (delta w Q) (Icc a b):=by
  let I:=Icc a b
  have R:ContinuousOn (fun t=>g (Q.r t)) I:=continuousOn_const.add (Q.rc.pow 2)
  have V:ContinuousOn (fun t=>lineSq (Q.r t) (Q.u t) (Q.v t)) I:=
    ((Q.uc.pow 2).div R (fun _ _=>(positive_g _).ne')).add ((Q.rc.pow 2).mul (Q.vc.pow 2))
  have S:=continuous_sin.comp_continuousOn Q.θc
  have A:ContinuousOn (fun t=>az (Q.r t) (Q.θ t)) I:=(Q.rc.pow 2).mul (S.pow 2)
  have D:ContinuousOn (fun t=>radicand (Q.r t) (Q.θ t) (Q.u t) (Q.v t) w (w+1/2)) I:=
    V.mul ((R.mul (A.add continuousOn_const)).sub (continuousOn_const.mul A))
  exact (continuous_sqrt.comp_continuousOn D).sub ((continuousOn_const.mul (vcont Q)).add
    (((Q.rc.pow 3).mul Q.vc).mul S))
theorem area_balance (w:ℝ) (Q:Arc a b) (forward:a≤b) :
    endpoint w Q-stationaryAction w Q=∫t:ℝ in a..b,delta w Q t := by
  have usable {f:ℝ→ℝ} (c:ContinuousOn f (Icc a b)):IntervalIntegrable f volume a b:=by
    apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le forward] using c
  have v:=usable (vcont Q);have d:=usable (deficit_cont w Q)
  have repr:lag w Q=fun t=> -2*w*zdot Q t-delta w Q t:=by
    funext t;have l:=action_deficit (Q.r t) (Q.θ t) (Q.u t) (Q.v t) w
    unfold lag zdot delta;linarith
  have bound:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le forward (zcont Q)
    (fun t ht=>D4FluxM2TorusNoether.primitive_jet (Q.rdot t ht) (Q.θdot t ht)) v
  change (∫t:ℝ in a..b,zdot Q t)=z Q b-z Q a at bound
  rw [stationaryAction,repr,intervalIntegral.integral_sub (v.const_mul _) d,
    intervalIntegral.integral_const_mul,bound,endpoint];ring
theorem maximum (w:ℝ) (Q:Arc a b) (forward:a≤b):stationaryAction w Q≤endpoint w Q := by
  have nonneg:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) forward (f:=delta w Q)
    (fun t=>nonnegative ..)
  linarith [area_balance w Q forward]
theorem equality (w:ℝ) (Q:Arc a b) (forward:a<b) :
    stationaryAction w Q=endpoint w Q ↔ calibrated w Q := by
  have sim (t:ℝ):delta w Q t=0 ↔ defect (Q.r t) (Q.θ t) (Q.u t) (Q.v t) w=0 ∧
      0≤calibration (Q.r t) (Q.θ t) (Q.u t) (Q.v t) w:=by
    unfold delta slack;rw [sub_eq_zero];exact saturated ..
  constructor
  · intro eq t ht;apply (sim t).mp
    by_contra nz
    have pos:0<delta w Q t:=lt_of_le_of_ne (nonnegative ..) (Ne.symm nz)
    have positiveIntegral:=intervalIntegral.integral_pos forward (deficit_cont w Q) (fun x _=>nonnegative ..) ⟨t,ht,pos⟩
    linarith [area_balance w Q forward.le]
  · intro cal
    have zero:(∫t:ℝ in a..b,delta w Q t)=0:=by
      calc
        _=∫_:ℝ in a..b,(0:ℝ):=intervalIntegral.integral_congr_Ioo_of_le forward.le
          (fun t ht=>(sim t).mpr (cal t ⟨ht.1.le,ht.2.le⟩))
        _=_:=by simp
    linarith [area_balance w Q forward.le]
theorem least_action_variation {w:ℝ} (forward:a<b) (Q:ℝ→Arc a b)
    (on:calibrated w (Q 0)) (ends:∀e,endpoint w (Q e)=endpoint w (Q 0))
    {p:ℝ} (jet:HasDerivAt (fun e=>stationaryAction w (Q e)) p 0):p=0 := by
  have sat:=(equality w (Q 0) forward).mpr on
  have extremum:IsLocalMax (fun e=>stationaryAction w (Q e)) 0:=by
    apply Eventually.of_forall
    intro e;exact (maximum w (Q e) forward.le).trans_eq ((ends e).trans sat.symm)
  exact jet.deriv.symm.trans extremum.deriv_eq_zero
end AdS4CFT3.D4FluxM2TorusStationarity
#print axioms AdS4CFT3.D4FluxM2TorusStationarity.equality
#print axioms AdS4CFT3.D4FluxM2TorusStationarity.least_action_variation
