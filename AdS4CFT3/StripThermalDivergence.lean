import AdS4CFT3.StripThermalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set Filter MeasureTheory
open scoped Topology

theorem horizon_slope_lower {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Icc (1/2) Z):
    1/(20*(1-t))≤slope Z t:=by
  have ti:t∈Ioo 0 1:=⟨by linarith [ht.1],ht.2.trans_lt hZ.2⟩
  have tz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ti.1,(mul_lt_mul_of_pos_left ti.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have b:0<black (Z*t):=black_pos tz
  have q:0<1-t^4:=StripRT.turnPositive ti
  have d:0<1-t:=sub_pos.mpr ti.2
  have zt:0≤Z*t:=tz.1.le
  have zt1:Z*t≤1:=tz.2.le
  have t2:t^2≤1:=pow_le_one₀ ti.1.le ti.2.le
  have t3:t^3≤1:=pow_le_one₀ ti.1.le ti.2.le
  have qb:1-t^4≤4*(1-t):=by
    calc 1-t^4=(1-t)*(1+t+t^2+t^3):=by ring
       _≤(1-t)*4:=mul_le_mul_of_nonneg_left (by linarith [ti.2]) d.le
       _=_:=by ring
  have bb:black (Z*t)≤6*(1-t):=by
    have ztb:(Z*t)^2≤1:=pow_le_one₀ zt zt1
    have s:1-Z*t≤2*(1-t):=by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) ti.1.le,sq_nonneg (1-t)]
    calc black (Z*t)=(1-Z*t)*(1+Z*t+(Z*t)^2):=by unfold black;ring
       _≤(1-Z*t)*3:=mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr zt1)
       _≤6*(1-t):=by linarith
  have prod: sqrt (1-t^4)*sqrt (black (Z*t))≤5*(1-t):=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt q.le,sq_sqrt b.le]
    have h:=mul_le_mul qb bb b.le (by positivity : 0≤4*(1-t))
    nlinarith [sq_nonneg (1-t)]
  have tp:1/4≤t^2:=by nlinarith [ht.1,sq_nonneg (t-1/2)]
  unfold slope StripRT.turnSlope
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (mul_pos (sqrt_pos.mpr q) (sqrt_pos.mpr b))).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr tp) d.le]

#print axioms horizon_slope_lower
end AdS4CFT3.StripThermal
