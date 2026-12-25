import AdS4CFT3.StripThermalGapLimit
import AdS4CFT3.WilsonM2
/-! Classical static rectangular Wilson worldsurface in the neutral
planar AdS4 black brane. The wrapped-circle membrane tension is an
overall multiplicative factor. The Lorentzian time tangent (or Euclidean
thermal time) changes the induced density relative to RT area:
z⁻²√(1+f(z)p²). This difference is essential for screening. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set MeasureTheory Filter
open scoped Topology
abbrev black := StripThermal.black
def metric (z p:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![black z/z^2,0;0,(1/black z+p^2)/z^2]
def density (z p:ℝ):ℝ:=sqrt (metric z p).det
def q (Z t:ℝ):ℝ:=sqrt (black Z)*t^2/sqrt (black (Z*t))
def turnSlope (Z t:ℝ):ℝ:=q Z t/(sqrt (1-(q Z t)^2)*sqrt (black (Z*t)))
def counter (Z t p:ℝ):ℝ:=(sqrt (1+black (Z*t)*p^2)-1)/t^2
def calibration (Z t:ℝ):ℝ:=(sqrt (1-(q Z t)^2)-1)/t^2

theorem induced_density {z:ℝ}(hz:z∈Ioo 0 1)(p:ℝ):
    density z p=sqrt (1+black z*p^2)/z^2:=by
  have f:=StripThermal.black_pos hz
  unfold density metric
  rw [Matrix.det_fin_two]
  change sqrt ((black z/z^2)*((1/black z+p^2)/z^2)-0*0)=_
  simp only [mul_zero,sub_zero]
  rw [show (black z/z^2)*((1/black z+p^2)/z^2)=(1+black z*p^2)/(z^2)^2 by field_simp [f.ne',hz.1.ne']]
  rw [Real.sqrt_div (by positivity),sqrt_sq (sq_nonneg _)]

theorem q_bounds {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):0<q Z t ∧ q Z t<1:=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have B:=StripThermal.black_pos hz
  have R:=StripThermal.black_pos hZ
  have cmp:black Z≤black (Z*t):=by
    change 1-Z^3≤1-(Z*t)^3
    exact sub_le_sub_left (pow_le_pow_left₀ hz.1.le (by nlinarith [mul_nonneg hZ.1.le (sub_nonneg.mpr ht.2.le)]) 3) 1
  have s:=sqrt_pos.mpr R
  have r:=sqrt_pos.mpr B
  unfold q
  refine ⟨div_pos (mul_pos s (sq_pos_of_pos ht.1)) r,?_⟩
  apply (div_lt_one r).mpr
  calc sqrt (black Z)*t^2<sqrt (black Z)*1:=mul_lt_mul_of_pos_left (pow_lt_one₀ ht.1.le ht.2 (by norm_num)) s
      _≤sqrt (black (Z*t)):=by simpa using sqrt_le_sqrt cmp

theorem point_bound {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1)(p:ℝ):
    calibration Z t+sqrt (black Z)*p≤counter Z t p:=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have B:=sqrt_pos.mpr (StripThermal.black_pos hz)
  have qb:=q_bounds hZ ht
  have ca:=StripRT.calibration_point qb.1.le qb.2.le (sqrt (black (Z*t))*p)
  rw [mul_pow,sq_sqrt (StripThermal.black_pos hz).le] at ca
  have e:q Z t*(sqrt (black (Z*t))*p)=sqrt (black Z)*t^2*p:=by
    unfold q
    set U:=sqrt (black (Z*t))
    have un:U≠0:=B.ne'
    field_simp [un]
  rw [e] at ca
  unfold calibration counter
  have h:(sqrt (1-q Z t^2)-1)/t^2+sqrt (black Z)*p=
    (sqrt (1-q Z t^2)+sqrt (black Z)*t^2*p-1)/t^2:=by field_simp [ht.1.ne'];ring
  rw [h]
  exact div_le_div_of_nonneg_right (sub_le_sub_right ca 1) (sq_nonneg t)

#print axioms induced_density
#print axioms point_bound
end AdS4CFT3.WilsonThermal
