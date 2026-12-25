import AdS4CFT3.HydroElectricRNFiniteChargeOrbit

/-!
# Restoring the thermodynamic and laboratory units of a charged shock

The drift-coordinate construction solves the composition BVP. It only
becomes a stationary charged-fluid solution when physical pressure,
shear viscosity, fixed conserved charge current, and proper Cartesian
length are restored simultaneously. This module gives the conversion
identities before invoking the global proper charts.
-/
noncomputable section
set_option maxHeartbeats 370000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

def deformation (q:ℝ) := (1+q^2)^(-1/3:ℝ)
def localRadius (p q:ℝ) := neutralRadius p*deformation q
def clock (p v:ℝ) := neutralRadius p*drift v*(1-v^2)
def convectiveScale (p v:ℝ) := (neutralRadius p)^2*drift v
def heatMobility (p v q:ℝ) := regularOhm q*RN.horizonTemp q (localRadius p q)/(1-v^2)
def driveUnits (j p v:ℝ) := j/convectiveScale p v

theorem def_positive (q:ℝ) : 0<deformation q := Real.rpow_pos_of_pos (by positivity) _
theorem deform_cont : Continuous deformation :=
  (show Continuous (fun q:ℝ=>1+q^2) by fun_prop).rpow_const (fun q=>Or.inl (show 1+q^2≠0 by positivity))

theorem square_deform (q:ℝ) : (deformation q)^2=(1+q^2)^(-2/3:ℝ) := by
  unfold deformation;rw [←Real.rpow_mul_natCast (by positivity)];norm_num

theorem cube_deform (q:ℝ) : (1+q^2)*(deformation q)^3=1 := by
  unfold deformation;rw [←Real.rpow_mul_natCast (by positivity)];norm_num [Real.rpow_neg_one]
  exact mul_inv_cancel₀ (by positivity)

theorem radius_units {p:ℝ} (pp:0<p) (q:ℝ) :
    0<localRadius p q ∧ RN.pressure q (localRadius p q)=p ∧
    RN.numberDensity q (localRadius p q)=(neutralRadius p)^2*normalizedNumber q ∧
    Neutral.ηOf p*(deformation q)^2=(localRadius p q)^2 := by
  have rp:0<neutralRadius p := Real.rpow_pos_of_pos pp _
  have r3:(neutralRadius p)^3=p := by
    unfold neutralRadius;rw [←Real.rpow_mul_natCast pp.le];norm_num
  have s:Neutral.ηOf p=(neutralRadius p)^2 := by
    unfold Neutral.ηOf neutralRadius;rw [←Real.rpow_mul_natCast pp.le];norm_num
  refine ⟨mul_pos rp (def_positive q),?_,?_,?_⟩
  · unfold RN.pressure localRadius;rw [mul_pow,r3,show (1+q^2)*(p*(deformation q)^3)=p*((1+q^2)*(deformation q)^3) by ring,cube_deform,mul_one]
  · unfold RN.numberDensity localRadius normalizedNumber;rw [mul_pow,square_deform];ring
  · rw [s];unfold localRadius;ring

theorem heat_jacobian {q:ℝ} (hot:q^2<3) :
    mobilitySlope q*deformation q=regularOhm q*((3-q^2)/(4*Real.pi))*forceSlope q := by
  have h:(1+q^2)^(1/3:ℝ)*deformation q=1 := by
    unfold deformation;rw [←Real.rpow_add (by positivity)];norm_num
  rw [←microscopic_mobility hot]
  calc _=(regularOhm q*((3-q^2)/(4*Real.pi))*forceSlope q)*((1+q^2)^(1/3:ℝ)*deformation q) := by ring
       _=_ := by rw [h,mul_one]

theorem rate_positive {p v:ℝ} (pp:0<p) (vp:0<v) (vl:v<1) :
    0<clock p v ∧ 0<convectiveScale p v := by
  have r:0<neutralRadius p := Real.rpow_pos_of_pos pp _
  have d:0<1-v^2 := by nlinarith only [mul_pos (sub_pos.mpr vl) (show 0<1+v by positivity)]
  have D:0<drift v := div_pos vp (Real.sqrt_pos_of_pos d)
  exact ⟨mul_pos (mul_pos r D) d,mul_pos (sq_pos_of_pos r) D⟩

theorem physical_charge_current {p v q j:ℝ} (pp:0<p) (vp:0<v) (vl:v<1) (hot:q^2<3) :
    let slope:=(normalizedNumber q-driveUnits j p v)/mobilitySlope q*clock p v/(deformation q)^2
    RN.numberDensity q (localRadius p q)*drift v-heatMobility p v q*(forceSlope q*slope)=j := by
  let r:=neutralRadius p;let h:=deformation q;let D:=drift v;let g:=normalizedNumber q;let c:=mobilitySlope q
  let T:=(3-q^2)/(4*Real.pi);let sigma:=regularOhm q;let d:=1-v^2
  have rr:0<r := Real.rpow_pos_of_pos pp _
  have dd:0<d := by unfold d;nlinarith only [mul_pos (sub_pos.mpr vl) (show 0<1+v by positivity)]
  have dr:0<D := div_pos vp (Real.sqrt_pos_of_pos dd)
  have hh:0<h := def_positive q;have cp:0<c := (constitutive_slope hot).1
  have eq:c*h=sigma*T*forceSlope q := heat_jacobian hot
  have temp:RN.horizonTemp q (localRadius p q)=r*h*T := by unfold RN.horizonTemp localRadius r h T;ring
  dsimp only;rw [(radius_units pp q).2.2.1,heatMobility,temp]
  change r^2*g*D-sigma*(r*h*T)/d*(forceSlope q*((g-j/(r^2*D))/c*(r*D*d)/h^2))=j
  field_simp [rr.ne',hh.ne',dd.ne',dr.ne',cp.ne']
  linear_combination (norm:=ring) (r^2*D*g-j)*eq

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
