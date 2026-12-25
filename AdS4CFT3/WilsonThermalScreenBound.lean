import AdS4CFT3.WilsonThermalHorizon
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
/-! A uniform integrable horizon majorant. In contrast to RT strips,
the connected Wilson width vanishes at the horizon because of the
factor f(Z)^(1/4). -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology

def horizonWeight (t:ℝ):ℝ:=(1-t)^(-(3/4:ℝ))
def horizonFactor (Z:ℝ):ℝ:=sqrt (sqrt (black Z))

theorem horizon_majorant {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    turnSlope Z t≤horizonFactor Z*horizonWeight t:=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have f0:0<black Z:=StripThermal.black_pos hZ
  have ft:0<black (Z*t):=StripThermal.black_pos hz
  have d:0<1-t:=sub_pos.mpr ht.2
  have gap:0<gapBlack Z t:=d.trans_le (gap_lower hZ ht)
  have p:black Z≤black (Z*t):=by
    change 1-Z^3≤1-(Z*t)^3
    exact sub_le_sub_left (pow_le_pow_left₀ hz.1.le (by nlinarith [mul_nonneg hZ.1.le (sub_nonneg.mpr ht.2.le)]) 3) 1
  have r:1-t≤black (Z*t):=by
    change 1-t≤1-(Z*t)^3
    have H:Z*t≤t:=by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hZ.2.le)]
    have H2:0≤Z*t:=hz.1.le
    have H3:(Z*t)^3≤t^3:=pow_le_pow_left₀ H2 H 3
    have H4:t^3≤t:=by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le : t^2≤1))]
    linarith
  set A:=sqrt (sqrt (black Z))
  set D:=sqrt (sqrt (1-t))
  have ap:0<A:=sqrt_pos.mpr (sqrt_pos.mpr f0)
  have dp:0<D:=sqrt_pos.mpr (sqrt_pos.mpr d)
  have a2:A^2=sqrt (black Z):=sq_sqrt (sqrt_nonneg _)
  have d2:D^2=sqrt (1-t):=sq_sqrt (sqrt_nonneg _)
  have g1:sqrt (black Z)*sqrt (1-t)≤black (Z*t):=by
    apply (sq_le_sq₀ (by positivity) ft.le).mp
    rw [mul_pow,sq_sqrt f0.le,sq_sqrt d.le,pow_two (black (Z*t))]
    exact mul_le_mul p r d.le ft.le
  have g2:A*D≤sqrt (black (Z*t)):=by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [mul_pow,a2,d2,sq_sqrt ft.le]
    exact g1
  have g3:D^2≤sqrt (gapBlack Z t):=by rw [d2];exact sqrt_le_sqrt (gap_lower hZ ht)
  have b: A*D^3≤sqrt (black (Z*t))*sqrt (gapBlack Z t):=by
    rw [show A*D^3=(A*D)*D^2 by ring]
    exact mul_le_mul g2 g3 (sq_nonneg _) (sqrt_nonneg _)
  rw [slope_exact hZ ht,←a2]
  have L:A^2*t^2/(sqrt (black (Z*t))*sqrt (gapBlack Z t))≤A^2/(A*D^3):=
    div_le_div₀ (sq_nonneg _) (by nlinarith [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le : t^2≤1))])
      (mul_pos ap (pow_pos dp 3)) b
  have eq:A^2/(A*D^3)=A*horizonWeight t:=by
    unfold horizonWeight
    have e:D^3=(1-t)^(3/4:ℝ):=by
      unfold D
      rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul d.le,←rpow_mul_natCast d.le]
      norm_num
    rw [e,rpow_neg d.le]
    field_simp [ap.ne',(rpow_pos_of_pos d (3/4)).ne']
  exact L.trans_eq eq

theorem horizon_weight_integrable:IntegrableOn horizonWeight (Ioo (0:ℝ) 1):=by
  have H:IntervalIntegrable (fun t:ℝ=>t^(-(3/4:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have H2:=H.comp_sub_left (c:=1)
  have E:IntervalIntegrable horizonWeight volume 0 1:=by
    unfold horizonWeight;simpa only [sub_self,sub_zero] using H2.symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp E

#print axioms horizon_majorant
#print axioms horizon_weight_integrable
end AdS4CFT3.WilsonThermal
