import AdS4CFT3.RenyiDiskRT
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
/-! # AdS4 vacuum strip area from its actual induced metric
For the translation-invariant strip surface x=X(z), the area
per unit transverse length in unit Poincaré AdS radius is
z⁻² sqrt(1+X'²). A pointwise calibration proves the Euler solution
minimizes a fixed-depth branch; the global turning depth will subsequently
be varied. Physics reference: Ryu–Takayanagi, hep-th/0603001. -/
noncomputable section
namespace AdS4CFT3.StripRT
open Real Set MeasureTheory Filter
open scoped Topology

def pullbackMetric (z p:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![(1+p^2)/z^2,0;0,1/z^2]
def areaDensity (z p:ℝ):ℝ:=sqrt (pullbackMetric z p).det

theorem induced_area {z:ℝ}(zp:0<z)(p:ℝ):areaDensity z p=sqrt (1+p^2)/z^2:=by
  unfold areaDensity pullbackMetric;rw [Matrix.det_fin_two]
  change sqrt ((1+p^2)/z^2*(1/z^2)-0*0)=_
  simp only [mul_zero,sub_zero]
  rw [show (1+p^2)/z^2*(1/z^2)=(1+p^2)/(z^2)^2 by ring]
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (sq_nonneg _)]

def turnSlope (t:ℝ):ℝ:=t^2/sqrt (1-t^4)
def counterDensity (t p:ℝ):ℝ:=(sqrt (1+p^2)-1)/t^2
def calibrationDensity (t:ℝ):ℝ:= -t^2/(1+sqrt (1-t^4))

theorem turnPositive {t:ℝ}(h:t∈Ioo (0:ℝ) 1):0<1-t^4:=sub_pos.mpr (pow_lt_one₀ h.1.le h.2 (by norm_num))
theorem turnSlope_nonneg (t:ℝ):0≤turnSlope t:=by unfold turnSlope;positivity

theorem calibration_point {q:ℝ}(q0:0≤q)(q1:q≤1)(p:ℝ):
    sqrt (1-q^2)+q*p≤sqrt (1+p^2):=by
  have s0:0≤1-q^2:=by nlinarith [mul_nonneg q0 (sub_nonneg.mpr q1)]
  have s:=Real.sq_sqrt s0
  have r:=Real.sq_sqrt (show 0≤1+p^2 by positivity)
  by_cases h:0≤sqrt (1-q^2)+q*p
  · apply (sq_le_sq₀ h (sqrt_nonneg _)).mp
    nlinarith [sq_nonneg (sqrt (1-q^2)*p-q)]
  · exact (le_of_not_ge h).trans (sqrt_nonneg _)

theorem calibration_renorm {t:ℝ}(ht:t∈Ioo (0:ℝ) 1)(p:ℝ):
    calibrationDensity t+p≤counterDensity t p:=by
  have q1:t^2≤1:=pow_le_one₀ ht.1.le ht.2.le
  have ca:=calibration_point (sq_nonneg t) q1 p
  rw [show (t^2)^2=t^4 by ring] at ca
  have he:calibrationDensity t=(sqrt (1-t^4)-1)/t^2:=by
    unfold calibrationDensity
    have s:=Real.sq_sqrt (turnPositive ht).le
    field_simp [ht.1.ne',show (1+sqrt (1-t^4))≠0 by positivity];nlinarith
  rw [he];unfold counterDensity
  rw [show (sqrt (1-t^4)-1)/t^2+p=(sqrt (1-t^4)-1+t^2*p)/t^2 by field_simp [ht.1.ne'] <;> ring]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)

theorem slope_momentum {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    turnSlope t/(sqrt (1+turnSlope t^2))=t^2:=by
  have d:0<sqrt (1-t^4):=sqrt_pos.mpr (turnPositive ht)
  have h:sqrt (1+turnSlope t^2)=1/sqrt (1-t^4):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (one_div_pos.mpr d).le).mp
    rw [sq_sqrt (by positivity),div_pow,one_pow,sq_sqrt (turnPositive ht).le]
    unfold turnSlope;rw [div_pow,sq_sqrt (turnPositive ht).le];field_simp [(turnPositive ht).ne'];ring
  rw [h];unfold turnSlope;field_simp [d.ne']

theorem calibration_saturates {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    calibrationDensity t+turnSlope t=counterDensity t (turnSlope t):=by
  have q:0<sqrt (1-t^4):=sqrt_pos.mpr (turnPositive ht)
  have s:=Real.sq_sqrt (turnPositive ht).le
  have h:sqrt (1+turnSlope t^2)=1/sqrt (1-t^4):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (one_div_pos.mpr q).le).mp
    rw [sq_sqrt (by positivity),div_pow,one_pow,sq_sqrt (turnPositive ht).le]
    unfold turnSlope;rw [div_pow,sq_sqrt (turnPositive ht).le];field_simp [(turnPositive ht).ne'];ring
  unfold calibrationDensity counterDensity;rw [h];unfold turnSlope
  field_simp [q.ne',ht.1.ne',show (1+sqrt (1-t^4))≠0 by positivity]
  nlinarith [congrArg (fun x:ℝ=>x*t^4) s]

#print axioms induced_area
#print axioms calibration_saturates
end AdS4CFT3.StripRT
