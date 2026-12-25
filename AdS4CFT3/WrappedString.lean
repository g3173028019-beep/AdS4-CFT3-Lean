import AdS4CFT3.HopfCalibration
import AdS4CFT3.TypeIIAScales
/-! Fundamental-string saddles wrapping the CP¹ of the ABJM reduction.
Direct geometric area gives the single-cover classical action; the
Kähler calibration gives a lower bound for arbitrary competitors
with the same integrated oriented class. This is a bosonic classical
action, not a derivation of the fluctuation prefactor/nonperturbative
partition function. See Cagnazzo--Sorokin--Wulff, arXiv:0911.5228. -/
noncomputable section
namespace AdS4CFT3.WrappedString
open Gravity HopfLineArea HopfCalibration TypeIIAScales MeasureTheory
open scoped Interval
def unitArea:ℝ:=∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,areaElement θ φ
def NG (R ls A:ℝ):ℝ:=R^2*A/(2*Real.pi*ls^2)
theorem S1 {k N:ℕ} [NeZero k] (v:Data k N):NG v.R v.ls unitArea=2*Real.pi*Real.sqrt (2*(N:ℝ)/k):=by
  have h:=string_radius v
  rw [NG,unitArea,geometric_area,show v.R^2*Real.pi/(2*Real.pi*v.ls^2)=(v.R/v.ls)^2/2 by field_simp [v.ls_pos.ne',Real.pi_ne_zero] <;> ring,h];ring
theorem boltzmann {k N:ℕ} [NeZero k] (v:Data k N):Real.exp (-NG v.R v.ls unitArea)=Real.exp (-2*Real.pi*Real.sqrt (2*(N:ℝ)/k)):=by rw [S1];congr 1;ring

/-- Chartwise competitors may be assembled with a measure; for the
homological conclusion, their integrated Kähler pairing is the
explicit hypothesis. No cycle, quantization, or path integral is
smuggled in by calling an arbitrary 2-plane field an immersion. -/
theorem area_bound {X:Type*} [MeasurableSpace X] (μ:Measure X) (u:X→SevenSphere) (a b:X→Transverse)
    (hi:Integrable (fun x=>ω (u x) (a x) (b x)) μ) (hA:Integrable (fun x=>area (u x) (a x) (b x)) μ)
    (d:ℤ) (degree:∫x,ω (u x) (a x) (b x) ∂μ=Real.pi*d):
    Real.pi*|(d:ℝ)|≤∫x,area (u x) (a x) (b x) ∂μ:=by
  calc Real.pi*|(d:ℝ)|=|∫x,ω (u x) (a x) (b x) ∂μ|:=by rw [degree,abs_mul,abs_of_pos Real.pi_pos]
       _≤∫x,|ω (u x) (a x) (b x)| ∂μ:=abs_integral_le_integral_abs
       _≤_:=integral_mono hi.abs hA (fun x=>wirtinger (u x) (a x) (b x))
theorem calibrated_bound {k N:ℕ} [NeZero k] (v:Data k N) {A:ℝ} {d:ℤ} (h:Real.pi*|(d:ℝ)|≤A):
    |(d:ℝ)| * (2*Real.pi*Real.sqrt (2*(N:ℝ)/k))≤NG v.R v.ls A:=by
  rw [←S1 v,NG,NG,unitArea,geometric_area]
  have hp:0<2*Real.pi*v.ls^2:=by have hh:=v.ls_pos;positivity
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right hp];nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg v.R)]
end AdS4CFT3.WrappedString
#print axioms AdS4CFT3.WrappedString.S1
#print axioms AdS4CFT3.WrappedString.area_bound
#print axioms AdS4CFT3.WrappedString.calibrated_bound
