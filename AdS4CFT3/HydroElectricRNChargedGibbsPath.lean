import AdS4CFT3.HydroElectricRNFiniteLaboratoryFront

/-!
# Exact charged Gibbs--Duhem derivative along a physical shock

Temperature and charge both vary through a finite viscous layer.
The relation used by the entropy current is verified from the actual
two-parameter RN equation of state, not borrowed from an isothermal or
adiabatic path. In particular the derivative of the heat force must
include both the horizon radius variation and the charge variation.
-/
noncomputable section
set_option maxHeartbeats 360000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

def inverseTemperature (q r:ℝ) := 4*Real.pi/(r*(3-q^2))
def inverseTempSlope (q r dq dr:ℝ) := -(4*Real.pi)*(dr*(3-q^2)-r*(2*q*dq))/(r*(3-q^2))^2
def pressureTangent (q r dq dr:ℝ) := 2*q*dq*r^3+(1+q^2)*(3*r^2*dr)

theorem temp_inverse {q r:ℝ} (rp:0<r) (hot:q^2<3) :
    inverseTemperature q r=1/RN.horizonTemp q r ∧ 0 < inverseTemperature q r := by
  have d:=sub_pos.mpr hot
  exact ⟨by unfold inverseTemperature RN.horizonTemp;rw [one_div,inv_div],div_pos (by positivity) (mul_pos rp d)⟩

theorem charged_euler {q r:ℝ} (rp:0<r) (hot:q^2<3) :
    3*inverseTemperature q r*RN.pressure q r-forceOfQ q*RN.numberDensity q r=4*Real.pi*r^2 := by
  unfold inverseTemperature RN.pressure forceOfQ RN.numberDensity;field_simp [rp.ne',(sub_pos.mpr hot).ne'];ring

theorem gibbs_tangent {q r:ℝ} (rp:0<r) (hot:q^2<3) (dq dr:ℝ) :
    3*RN.pressure q r*inverseTempSlope q r dq dr=RN.numberDensity q r*(forceSlope q*dq)-
      inverseTemperature q r*pressureTangent q r dq dr := by
  unfold inverseTempSlope forceSlope inverseTemperature RN.pressure RN.numberDensity pressureTangent
  field_simp [rp.ne',(sub_pos.mpr hot).ne'];ring

theorem inverse_path {q r:ℝ→ℝ} {x dq dr:ℝ} (Q:HasDerivAt q dq x) (R:HasDerivAt r dr x)
    (rp:0<r x) (hot:(q x)^2<3) :
    HasDerivAt (fun z=>inverseTemperature (q z) (r z)) (inverseTempSlope (q x) (r x) dq dr) x := by
  have b:HasDerivAt (fun z=>r z*(3-(q z)^2)) (dr*(3-(q x)^2)-r x*(2*q x*dq)) x := by
    apply (R.fun_mul ((Q.fun_pow 2).const_sub 3)).congr_deriv;ring
  apply ((hasDerivAt_const x (4*Real.pi)).fun_div b (mul_ne_zero rp.ne' (sub_pos.mpr hot).ne')).congr_deriv
  unfold inverseTempSlope;ring

theorem pressure_path {q r:ℝ→ℝ} {x dq dr:ℝ} (Q:HasDerivAt q dq x) (R:HasDerivAt r dr x) :
    HasDerivAt (fun z=>RN.pressure (q z) (r z)) (pressureTangent (q x) (r x) dq dr) x := by
  apply (((Q.fun_pow 2).const_add 1).fun_mul (R.fun_pow 3)).congr_deriv;unfold pressureTangent;ring

theorem local_radius_differentiable {p q:ℝ→ℝ} {x:ℝ} (P:DifferentiableAt ℝ p x) (Q:DifferentiableAt ℝ q x) (pp:0<p x) :
    DifferentiableAt ℝ (fun z=>localRadius (p z) (q z)) x := by
  have a:DifferentiableAt ℝ (fun z=>neutralRadius (p z)) x := P.rpow_const (Or.inl pp.ne')
  have g:DifferentiableAt ℝ (fun z=>1+(q z)^2) x := (Q.pow 2).const_add 1
  have d:DifferentiableAt ℝ (fun z=>deformation (q z)) x := g.rpow_const (Or.inl (show 1+(q x)^2≠0 by positivity))
  exact a.mul d

theorem heat_positive {p v q:ℝ} (pp:0<p) (vp:0<v) (vl:v<1) (hot:q^2<3) : 0<heatMobility p v q := by
  have d:0<1-v^2 := by nlinarith only [mul_pos (sub_pos.mpr vl) (show 0<1+v by positivity)]
  have sigma:0<regularOhm q := by
    unfold regularOhm DC.h;apply sq_pos_of_ne_zero;exact (div_pos (sub_pos.mpr hot) (by positivity)).ne'
  have temp:0<RN.horizonTemp q (localRadius p q) := by
    unfold RN.horizonTemp;exact div_pos (mul_pos (radius_units pp q).1 (sub_pos.mpr hot)) (by positivity)
  exact div_pos (mul_pos sigma temp) d

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
