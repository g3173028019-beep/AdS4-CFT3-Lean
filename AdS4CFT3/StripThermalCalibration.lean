import AdS4CFT3.StripRTPhysicalCutoff
import AdS4CFT3.PlanarTransportMetric
/-! # Planar AdS4 Schwarzschild thermal strip (horizon set to one).
The Schwarzschild blackening function is 1-z³, the neutral case of the
planar geometry. Work on the static slice, 0<z<1. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set
def black (z:ℝ):ℝ:=1-z^3
def pullback (z p:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![(1/black z+p^2)/z^2,0;0,1/z^2]
def density (z p:ℝ):ℝ:=sqrt (pullback z p).det
def slope (Z t:ℝ):ℝ:=StripRT.turnSlope t/sqrt (black (Z*t))
def cal (Z t:ℝ):ℝ:=(sqrt (1-t^4)/sqrt (black (Z*t))-1)/t^2
def counter (Z t p:ℝ):ℝ:=(sqrt (1/black (Z*t)+p^2)-1)/t^2

theorem black_pos {z:ℝ}(hz:z∈Ioo 0 1):0<black z:=by
  unfold black;exact sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by norm_num))

theorem pulled_density {z:ℝ}(hz:z∈Ioo 0 1)(p:ℝ):
    density z p=sqrt (1/black z+p^2)/z^2:=by
  unfold density pullback
  rw [Matrix.det_fin_two]
  change sqrt ((1/black z+p^2)/z^2*(1/z^2)-0*0)=_
  simp only [mul_zero,sub_zero]
  rw [show (1/black z+p^2)/z^2*(1/z^2)=(1/black z+p^2)/(z^2)^2 by ring]
  rw [Real.sqrt_div (by have:=black_pos hz;positivity),Real.sqrt_sq (sq_nonneg _)]

theorem calibration {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1)(p:ℝ):
    cal Z t+p≤counter Z t p:=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have s:0<sqrt (black (Z*t)):=sqrt_pos.mpr (black_pos hz)
  have ca:=StripRT.calibration_point (sq_nonneg t) (pow_le_one₀ ht.1.le ht.2.le) (sqrt (black (Z*t))*p)
  rw [show (t^2)^2=t^4 by ring] at ca
  have a:sqrt (1/black (Z*t)+p^2)=sqrt (1+(sqrt (black (Z*t))*p)^2)/sqrt (black (Z*t)):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by have:=black_pos hz;positivity),div_pow,sq_sqrt (by positivity),
      mul_pow,sq_sqrt (black_pos hz).le]
    field_simp [(black_pos hz).ne']
  unfold cal counter
  rw [a]
  have h:=div_le_div_of_nonneg_right ca s.le
  set B:=sqrt (black (Z*t))
  rw [add_div,show t^2*(B*p)/B=t^2*p by field_simp [s.ne']] at h
  rw [show (sqrt (1-t^4)/B-1)/t^2+p=(sqrt (1-t^4)/B+t^2*p-1)/t^2 by field_simp [ht.1.ne'] <;>ring]
  exact div_le_div_of_nonneg_right (sub_le_sub_right h 1) (sq_nonneg t)

theorem calibration_eq {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    cal Z t+slope Z t=counter Z t (slope Z t):=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have s:0<sqrt (black (Z*t)):=sqrt_pos.mpr (black_pos hz)
  have q:0<sqrt (1-t^4):=sqrt_pos.mpr (StripRT.turnPositive ht)
  have e:sqrt (1/black (Z*t)+slope Z t^2)=1/(sqrt (black (Z*t))*sqrt (1-t^4)):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by have:=black_pos hz;positivity),div_pow,one_pow,mul_pow,
      sq_sqrt (black_pos hz).le,sq_sqrt (StripRT.turnPositive ht).le]
    unfold slope StripRT.turnSlope
    rw [div_pow,div_pow,sq_sqrt (black_pos hz).le,sq_sqrt (StripRT.turnPositive ht).le]
    field_simp [(black_pos hz).ne',(StripRT.turnPositive ht).ne'] <;> ring
  unfold cal counter
  rw [e]
  unfold slope StripRT.turnSlope
  set B:=sqrt (black (Z*t))
  set Q:=sqrt (1-t^4)
  have hq:Q^2=1-t^4:=Real.sq_sqrt (StripRT.turnPositive ht).le
  field_simp [s.ne',q.ne',ht.1.ne']
  nlinarith

#print axioms calibration
#print axioms calibration_eq
end AdS4CFT3.StripThermal
