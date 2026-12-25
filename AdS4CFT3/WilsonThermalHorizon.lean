import AdS4CFT3.WilsonThermalSlope
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology
def gapBlack (Z t:ℝ):ℝ:=black (Z*t)-black Z*t^4

theorem gap_factor (Z t:ℝ):
    gapBlack Z t=(1-t)*(1+t+t^2+black Z*t^3):=by
  unfold gapBlack black StripThermal.black;ring

theorem gap_lower {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    1-t≤gapBlack Z t:=by
  rw [gap_factor]
  have b:=StripThermal.black_pos hZ
  have h:1≤1+t+t^2+black Z*t^3:=by
    have hb:0≤black Z*t^3:=mul_nonneg b.le (pow_nonneg ht.1.le 3)
    linarith [ht.1,sq_nonneg t]
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2.le)]

theorem slope_exact {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    turnSlope Z t=sqrt (black Z)*t^2/(sqrt (black (Z*t))*sqrt (gapBlack Z t)):=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have B:=StripThermal.black_pos hz
  have z:=StripThermal.black_pos hZ
  have gp:0<gapBlack Z t:=(sub_pos.mpr ht.2).trans_le (gap_lower hZ ht)
  have sq:(q Z t)^2=black Z*t^4/black (Z*t):=by
    unfold q
    rw [div_pow,mul_pow,sq_sqrt z.le,sq_sqrt B.le]
    ring
  have e:sqrt (1-(q Z t)^2)*sqrt (black (Z*t))=sqrt (gapBlack Z t):=by
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    have qp:=q_bounds hZ ht
    rw [mul_pow,sq_sqrt (sub_nonneg.mpr (pow_le_one₀ qp.1.le qp.2.le)),sq_sqrt B.le,sq_sqrt gp.le,sq]
    unfold gapBlack
    set F:=black (Z*t)
    have Fne:F≠0:=B.ne'
    field_simp [Fne]
    rw [show StripThermal.black (t*Z)=F by unfold F;rw [mul_comm]]
    ring
  unfold turnSlope
  rw [e]
  unfold q
  rw [div_div]
#print axioms slope_exact
end AdS4CFT3.WilsonThermal
