import AdS4CFT3.StripThermalWidth
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set MeasureTheory Filter
open scoped Topology

def calD (Z t:ℝ):ℝ:=3*Z^2*t*sqrt (1-t^4)/(2*(sqrt (black (Z*t)))^3)
def offsetD (Z:ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,calD Z t

theorem cal_deriv {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    HasDerivAt (fun Z=>cal Z t) (calD Z t) Z:=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have hb:=black_pos hz
  have h:HasDerivAt (fun z:ℝ=>black (z*t)) (-3*Z^2*t^3) Z:=by
    unfold black
    convert (((hasDerivAt_id' Z).mul_const t).pow 3).const_sub 1 using 1 <;> ring
  have S:=h.sqrt hb.ne'
  have D:=(((hasDerivAt_const Z (sqrt (1-t^4))).fun_div S (sqrt_pos.mpr hb).ne').sub_const 1).div_const (t^2)
  convert D using 1
  · unfold cal; rfl
  · unfold calD
    set B:=sqrt (black (Z*t))
    field_simp [(sqrt_pos.mpr hb).ne',ht.1.ne'] <;>ring

theorem calD_bound {r Z t:ℝ}(hr:r∈Ioo 0 1)(hZ:Z∈Ioo 0 r)(ht:t∈Ioo 0 1):
    ‖calD Z t‖≤3/(2*(sqrt (black r))^3):=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le.trans hr.2.le)⟩
  have b:=black_pos hz
  have br:=black_pos hr
  have hB:black r≤black (Z*t):=by
    unfold black;apply sub_le_sub_left
    exact pow_le_pow_left₀ hz.1.le (by nlinarith [mul_nonneg hZ.1.le (sub_nonneg.mpr ht.2.le),hZ.2.le]) 3
  have q:sqrt (1-t^4)≤1:=by
    apply (sq_le_sq₀ (sqrt_nonneg _) zero_le_one).mp
    rw [sq_sqrt (StripRT.turnPositive ht).le];nlinarith [pow_nonneg ht.1.le 4]
  have tp:0<t:=ht.1
  have num:0≤3*Z^2*t*sqrt (1-t^4):=by positivity
  have p:3*Z^2*t*sqrt (1-t^4)≤3:=by
    have h1:Z^2≤1:=pow_le_one₀ hZ.1.le (hZ.2.le.trans hr.2.le)
    calc 3*Z^2*t*sqrt (1-t^4)≤3*Z^2*t*1:=mul_le_mul_of_nonneg_left q (by positivity)
      _≤3*Z^2*1:=by simpa using mul_le_mul_of_nonneg_left ht.2.le (by positivity : 0≤3*Z^2)
      _≤3:=by linarith
  unfold calD
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg num (by positivity))]
  apply div_le_div₀ (by positivity) p (by positivity : 0<2*(sqrt (black r))^3)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hB) 3) (by norm_num)

theorem offset_derivative {Z:ℝ}(hz:Z∈Ioo 0 1):
    HasDerivAt offset (offsetD Z) Z:=by
  let r:ℝ:=(1+Z)/2
  have hr:r∈Ioo 0 1:=⟨by dsimp [r];linarith [hz.1],by dsimp [r];linarith [hz.2]⟩
  have hZ:Z∈Ioo 0 r:=⟨hz.1,by dsimp [r];linarith [hz.2]⟩
  have d:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=cal) (F':=calD) (bound:=fun _:ℝ=>3/(2*(sqrt (black r))^3))
    (μ:=volume.restrict (Ioo (0:ℝ) 1)) (isOpen_Ioo.mem_nhds hZ)
    (Eventually.of_forall (fun u=>(show Measurable (cal u) by unfold cal black;fun_prop).aestronglyMeasurable))
    (cal_integrable hz)
    ((show Measurable (calD Z) by unfold calD black;fun_prop).aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        intro u hu;exact calD_bound hr hu ht)
    (by simp)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        intro u hu;exact cal_deriv ⟨hu.1,hu.2.trans hr.2⟩ ht)
  exact d.2

#print axioms cal_deriv
#print axioms offset_derivative
end AdS4CFT3.StripThermal
