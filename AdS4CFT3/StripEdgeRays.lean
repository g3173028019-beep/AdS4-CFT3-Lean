import AdS4CFT3.StripEdgeDomain
/-! # Complex approach at fixed angle to the imaginary mass edge
The actual oscillatory phase has the limiting product-exponential
characteristic function. This is a ray asymptotic, not a meromorphic
continuation across the edge. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def angle (h:ℝ):ℂ:=1+Complex.I*h
def sourceAt (h T:ℝ):ℂ:=(h/T:ℝ)+Complex.I*(w T)
lemma angle_ne (h:ℝ):angle h≠0:=by
  intro he;have H:=congrArg Complex.re he
  simp [angle,Complex.mul_re] at H
lemma one_exp (h:ℝ):(∫y:ℝ,char (-h) y*(expo y:ℂ))=(angle h)⁻¹:=by
  have hc:(-(angle h)).re<0:=by simp [angle,Complex.mul_re]
  have he(y:ℝ):char (-h) y*(expo y:ℂ)=(Ioi (0:ℝ)).indicator (fun t:ℝ=>Complex.exp (-(angle h)*t)) y:=by
    by_cases hy:y∈Ioi (0:ℝ)
    · rw [indicator_of_mem hy,expo,indicator_of_mem hy,char,Complex.ofReal_exp,←Complex.exp_add];congr 1;unfold angle;push_cast;ring
    · rw [indicator_of_notMem hy,expo,indicator_of_notMem hy];simp
  simp_rw [he];rw [integral_indicator measurableSet_Ioi,integral_exp_mul_complex_Ioi hc];simp [one_div]
lemma multi_exp (h:ℝ) (n:ℕ):(∫y:Vec n,twist (-h) y*(limitD y:ℂ))=(angle h)⁻¹^n:=by
  have he(y:Vec n):twist (-h) y*(limitD y:ℂ)=∏i,char (-h) (y i)*(expo (y i):ℂ):=by
    rw [twist_prod,limitD];push_cast;rw [Finset.prod_mul_distrib]
  simp_rw [he];rw [integral_fintype_prod_volume_eq_pow (ι:=Fin n) (fun s:ℝ=>char (-h) s*(expo s:ℂ)),Fintype.card_fin,one_exp]
lemma fourier_limit {k:ℕ} (hk:0<k) (n:ℕ) (a h:ℝ):
    Tendsto (fun T=>∫y:Vec n,twist (-h) y*(shape k a T y:ℂ)) atTop (𝓝 ((angle h)⁻¹^n)):=by
  rw [←multi_exp h n]
  apply tendsto_integral_filter_of_dominated_convergence (@envelope n)
  · exact .of_forall fun T=>((twist_cont _).mul (Complex.continuous_ofReal.comp (shape_cont n k a T))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    exact .of_forall fun y=>by simpa only [norm_mul,twist_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (shape_bounds k a hT y).1] using (shape_bounds k a hT y).2
  · exact envelope_int n
  · filter_upwards [shape_limit hk n a] with y hy;exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hy).const_mul _
lemma complex_chart {k n:ℕ} (hk:0<k) {T:ℝ} (hT:0<T) (d h:ℝ) (y:Vec n):
    Mixed.fredIntegrand k d (sourceAt h T) (dil T y)=twist (-h) y*(coef k n |d/2|:ℂ)*(shape k |d/2| T y:ℂ):=by
  have hU:total (dil T y)=(2*T)*total y:=by simp [total,dil,Finset.mul_sum,smul_eq_mul]
  have H:Mixed.fredIntegrand k d (sourceAt h T) (dil T y)=
      twist (-h) y*Mixed.fredIntegrand k d (Complex.I*(w T)) (dil T y):=by
    have he: -Complex.I*sourceAt h T*(total (dil T y))/2=
        (((-h*total y:ℝ):ℂ)*Complex.I)+ -Complex.I*(Complex.I*(w T))*(total (dil T y))/2:=by
      unfold sourceAt;rw [hU];push_cast;field_simp [(show (T:ℂ)≠0 by exact_mod_cast hT.ne')] <;> ring
    unfold Mixed.fredIntegrand twist char;rw [he,Complex.exp_add];ring
  rw [H,Mixed.fred_identity hk,w,chart hk hT.ne'];push_cast;ring
theorem partition_ray {k:ℕ} (hk:0<k) (n:ℕ) (m h:ℝ):
    Tendsto (fun T:ℝ=>Mixed.sourceZ k n m (sourceAt h T)/(T:ℂ)^n) atTop
      (𝓝 ((coeff k n (LDP.a m):ℂ)*(angle h)⁻¹^n)):=by
  let a:=LDP.a m;let d:=-π*m
  apply ((fourier_limit hk n a h).const_mul (coeff k n a:ℂ)).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have hpos:0<T:=by linarith
  have hs: |(sourceAt h T).im|<1:=by simpa [sourceAt,Complex.mul_im] using admissible hT
  rw [Mixed.source_eq hk n m hs,Mixed.fredholm]
  let F:=@Mixed.fredIntegrand n k d (sourceAt h T)
  have hJ:=Measure.integral_comp_smul_of_nonneg volume F (2*T) (hR:=by positivity)
  rw [Module.finrank_pi,Fintype.card_fin,Complex.real_smul] at hJ
  have he(y:Vec n):F ((2*T) • y)=(coef k n a:ℂ)*(twist (-h) y*(shape k a T y:ℂ)):=by
    change Mixed.fredIntegrand k d (sourceAt h T) (dil T y)=_
    rw [complex_chart hk hpos];change twist (-h) y*(coef k n a:ℂ)*(shape k a T y:ℂ)=_;ring
  simp_rw [he,integral_const_mul] at hJ
  have hc:coeff k n a=2^n*coef k n a/(n.factorial:ℝ):=by
    unfold coef coeff;rw [←mul_assoc,←mul_pow,←mul_pow];congr 2;field_simp [(cosh_pos _).ne'];ring
  rw [hc];push_cast at hJ ⊢
  change _= (∫x:Vec n,F x)/(n.factorial:ℂ)/(T:ℂ)^n
  have H:(2:ℂ)^n*(coef k n a:ℂ)/(n.factorial:ℂ)*(∫y:Vec n,twist (-h) y*(shape k a T y:ℂ))=
      (2:ℂ)^n/(n.factorial:ℂ)*((coef k n a:ℂ)*(∫y:Vec n,twist (-h) y*(shape k a T y:ℂ))):=by ring
  rw [H,hJ,mul_pow];field_simp [(show (T:ℂ)≠0 by exact_mod_cast hpos.ne')] <;> ring
end AdS4CFT3.MassGas.Edge
