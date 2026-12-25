import AdS4CFT3.MellinFlatPoleMaster
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Condensation of the AdS Mellin pole tower in the flat-space limit
We control the endpoint of the summed pole kernel with uniform bounds and
Wallis' exact sine moments, not a substitution of an unproved continuum
density for the discrete spectrum. -/
namespace AdS4CFT3.MellinFlatBranch
open Real MeasureTheory Set Filter Finset MellinFlatPoleMaster
open scoped Topology
noncomputable section
def I (N:ℕ):ℝ:=∫x,sin x^(2*N) ∂ray (π/2)
theorem Ipos (N:ℕ):0≤I N:=by
  apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) (π/2)) measurableSet_Ioo] with x hx
  exact pow_nonneg (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])).le _
theorem Irec (N:ℕ):I (N+1)=(2*(N:ℝ)+1)/(2*N+2)*I N:=by
  simp only [I,ray_int pi_div_two_pos.le,Nat.mul_add,Nat.mul_one,integral_sin_pow (a:=0) (b:=π/2) (2*N)]
  push_cast;simp
theorem exactWallis (N:ℕ): Wallis.W N*(2*(N:ℝ)+1)*I N^2=(π/2)^2:=by
  induction N with
  | zero=>simp [Wallis.W,I,ray_int pi_div_two_pos.le]
  | succ N ih=>
    rw [Wallis.W_succ,Irec];push_cast
    calc _=Wallis.W N*(2*(N:ℝ)+1)*I N^2:=by field_simp <;>ring
         _=_:=ih
def v (N:ℕ):ℝ:=1/((N:ℝ)+1)
theorem v0:Tendsto v atTop (𝓝 0):=by
  change Tendsto (fun N:ℕ=>1/((N:ℝ)+1)) atTop (𝓝 0)
  simp_rw [one_div]
  exact ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))).inv_tendsto_atTop
theorem sqId (N:ℕ):(sqrt ((N:ℝ)+1)*I N)^2=(π/2)^2/((2-v N)*Wallis.W N):=by
  have h:=exactWallis N
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have v1:v N≤1:=by unfold v;apply (div_le_one (by positivity)).2;linarith [Nat.cast_nonneg (α:=ℝ) N]
  apply (eq_div_iff (mul_ne_zero (by linarith) (Wallis.W_pos N).ne')).2
  have e:((N:ℝ)+1)*(2-v N)=2*N+1:=by unfold v;field_simp <;>ring
  calc _=Wallis.W N*(((N:ℝ)+1)*(2-v N))*I N^2:=by ring
       _=_:=by rw [e,h]
theorem wallisLimit:Tendsto (fun N:ℕ=>sqrt ((N:ℝ)+1)*I N) atTop (𝓝 (sqrt π/2)):=by
  let R:=fun t:ℝ×ℝ=>(π/2)^2/((2-t.1)*t.2)
  have c:ContinuousAt R (0,π/2):=by unfold R;fun_prop (disch:=norm_num [pi_ne_zero])
  have h:=c.tendsto.comp (v0.prodMk_nhds Wallis.tendsto_W_nhds_pi_div_two)
  have hs:Tendsto (fun N:ℕ=>(sqrt ((N:ℝ)+1)*I N)^2) atTop (𝓝 (π/4)):=by
    convert! h using 1
    · funext N;exact sqId N
    · unfold R;dsimp;field_simp [pi_ne_zero];ring
  have r:=hs.sqrt
  convert! r using 1
  · funext N;simp [sqrt_sq (mul_nonneg (sqrt_nonneg _) (Ipos N))]
  · rw [sqrt_div pi_pos.le];norm_num
theorem sin_cos_area (k:ℕ):(∫x,sin x^k*cos x ∂ray (π/2))=1/((k:ℝ)+1):=by
  let F:=fun x:ℝ=>sin x^(k+1)/((k:ℝ)+1)
  have hd (x:ℝ):HasDerivAt F (sin x^k*cos x) x:=by
    dsimp [F];convert! ((hasDerivAt_sin x).pow (k+1)).div_const ((k:ℝ)+1) using 1
    push_cast;field_simp <;>ring
  have hc:Continuous (fun x:ℝ=>sin x^k*cos x):=by fun_prop
  rw [ray_int pi_div_two_pos.le,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hc.intervalIntegrable ..)]
  simp [F]
theorem errorBound (N:ℕ):0≤π/2*I N-moment N ∧ π/2*I N-moment N≤π/2/(2*(N:ℝ)+1):=by
  let μ:=ray (π/2)
  have eq:π/2*I N-moment N=∫x,(π/2-x)*sin x^(2*N) ∂μ:=by
    unfold I moment;rw [←integral_const_mul,←integral_sub (ci pi_div_two_pos.le (by fun_prop)) (ci pi_div_two_pos.le (by fun_prop))]
    apply integral_congr_ae;filter_upwards with x;ring
  rw [eq];constructor
  · apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) (π/2)) measurableSet_Ioo] with x hx
    exact mul_nonneg (by linarith [hx.2]) (pow_nonneg (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])).le _)
  · calc _≤∫x,π/2*(sin x^(2*N)*cos x) ∂μ:=by
           apply integral_mono_ae (ci pi_div_two_pos.le (by fun_prop)) (ci pi_div_two_pos.le (by fun_prop))
           filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) (π/2)) measurableSet_Ioo] with x hx
           have a:=mul_le_sin (x:=π/2-x) (by linarith [hx.2]) (by linarith [hx.1])
           rw [sin_pi_div_two_sub] at a
           have b:π/2-x≤π/2*cos x:=by field_simp [pi_pos] at a ⊢ <;>linarith
           have s:=sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
           nlinarith only [mul_le_mul_of_nonneg_right b (pow_nonneg s.le (2*N))]
         _=_:=by rw [integral_const_mul,sin_cos_area];push_cast;ring
def C:ℝ:=π*sqrt π/4
theorem discrete:Tendsto (fun N:ℕ=>sqrt ((N:ℝ)+1)*master N) atTop (𝓝 C):=by
  have bound (N:ℕ):sqrt ((N:ℝ)+1)*(π/2*I N-moment N)≤π/2*sqrt (v N):=by
    have h:=mul_le_mul_of_nonneg_left (errorBound N).2 (sqrt_nonneg ((N:ℝ)+1))
    calc _≤_:=h
         _≤sqrt ((N:ℝ)+1)*(π/2/((N:ℝ)+1)):=by gcongr;linarith [Nat.cast_nonneg (α:=ℝ) N]
         _=_:=by unfold v;rw [sqrt_div (by norm_num),sqrt_one];field_simp [(sqrt_pos.2 (by positivity:(0:ℝ)<N+1)).ne'];nlinarith only [sq_sqrt (by positivity:0≤(N:ℝ)+1)]
  have z:Tendsto (fun N:ℕ=>sqrt ((N:ℝ)+1)*(π/2*I N-moment N)) atTop (𝓝 0):=by
    apply squeeze_zero (fun N=>mul_nonneg (sqrt_nonneg _) (errorBound N).1) bound
    simpa using v0.sqrt.const_mul (π/2)
  have h:=(wallisLimit.const_mul (π/2)).sub z
  convert! h using 1
  · funext N;rw [master_nat];ring
  · unfold C;ring
#print axioms exactWallis
#print axioms discrete
end
end AdS4CFT3.MellinFlatBranch
