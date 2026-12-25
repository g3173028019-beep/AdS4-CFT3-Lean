import AdS4CFT3.MellinLongLoop
import AdS4CFT3.MellinDescendantWeights
/-! # The exact large-spin normalization and positivity of the inversion kernel
The factorial/Gamma prefactor is a rational function of spin. The positive
Euler kernel decreases in spin pointwise for each x>0. -/
namespace AdS4CFT3.MellinLoopRegge
open Real MeasureTheory Set Filter MellinInversionZeta MellinInversionFamily
open MellinTwistFourOPE MellinDescendantWeights
open scoped Topology
noncomputable section
def mag (j:ℕ):ℚ:=let x:ℚ:=j;12288*(2*x+3)*(2*x+5)^2*(2*x+7)/((x+1)*(x+2)*(x+3)*(x+4))
theorem duplication (n:ℕ):((2*n+1).factorial:ℚ)/(n.factorial:ℚ)^2=
    (2*(n:ℚ)+1)*4^n*hf n/n.factorial:=by
  have c:=Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega)
  rw [show 2*n-n=n by omega] at c
  have h:(MellinAllSpin.N n)*(n.factorial:ℚ)*n.factorial=(2*n).factorial:=by unfold MellinAllSpin.N;exact_mod_cast c
  rw [centralQ] at h;rw [Nat.factorial_succ];push_cast
  field_simp [Nat.factorial_ne_zero] at h;rw [←h];field_simp [Nat.factorial_ne_zero] <;>ring
set_option maxHeartbeats 2500000 in
theorem simple (j:ℕ):MellinLongLoop.normQ j= -mag j:=by
  unfold MellinLongLoop.normQ mag;dsimp only;rw [duplication];unfold a2
  have f:(j.factorial:ℚ)≠0:=by positivity
  have p:0<hf j:=by unfold hf;positivity
  simp only [Nat.add_assoc,Nat.reduceAdd,hf_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
  field_simp [f,p.ne'] <;>ring
theorem mag_pos (j:ℕ):0<(mag j:ℝ):=by unfold mag;push_cast;positivity
theorem ratio (j:ℕ):mag (j+1)/mag j=
    ((j:ℚ)+1)*(2*j+7)*(2*j+9)/(((j:ℚ)+5)*(2*j+3)*(2*j+5)):=by
  unfold mag;push_cast;field_simp <;>ring
theorem decreasing (j:ℕ):mag (j+1)<mag j:=by
  have p:0<mag j:=by unfold mag;positivity
  apply (div_lt_one p).mp;rw [ratio,div_lt_one (by positivity)]
  have h:((j:ℚ)+5)*(2*j+3)*(2*j+5)-((j:ℚ)+1)*(2*j+7)*(2*j+9)=12:=by ring
  linarith
def point (n:ℕ)(x t:ℝ):=t^n*(1-t)^n/(x+t)^(n+1)
def r (x t:ℝ):=t*(1-t)/(x+t)
theorem factor (n:ℕ)(x t:ℝ):point n x t=(r x t)^n/(x+t):=by
  unfold point r;rw [div_pow,mul_pow,pow_succ,div_div]
theorem point_int (n:ℕ){x:ℝ}(hx:0<x):Integrable (point n x) mu:=by
  have hd:∀t∈Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  apply MellinInversionLegendre.ci;unfold point;fun_prop (disch:=intro t ht;exact pow_ne_zero _ (hd t ht))
theorem r_bound {x t:ℝ}(hx:0<x)(ht:t∈Ioo (0:ℝ) 1):0<r x t ∧ r x t≤1/(1+x):=by
  obtain ⟨hp,hl⟩:=ht;unfold r;constructor
  · positivity
  · calc
      t*(1-t)/(x+t) ≤ t/(x+t):=by apply div_le_div_of_nonneg_right _ (by positivity);nlinarith
      _ ≤ 1/(1+x):=by rw [div_le_div_iff₀ (by positivity) (by positivity)];nlinarith [mul_lt_mul_of_pos_left hl hx]
theorem pos_on {f:ℝ→ℝ}{s:Set ℝ}(hs:MeasurableSet s)(hm:0<volume s)(hf:IntegrableOn f s)(hp:∀t∈s,0<f t):
    0<∫t in s,f t:=by
  apply (integral_pos_iff_support_of_nonneg_ae (by filter_upwards [ae_restrict_mem hs] with t ht;exact (hp t ht).le) hf).2
  have inc:s⊆Function.support f:=fun t ht=>(hp t ht).ne'
  have nz:0<(volume.restrict s) s:=by simpa [Measure.restrict_apply hs] using hm
  exact nz.trans_le (measure_mono inc)
theorem E_pos (n:ℕ){x:ℝ}(hx:0<x):0<E n x:=by
  apply pos_on measurableSet_Ioo (by simp [Real.volume_Ioo]) (point_int n hx)
  intro t ht;rw [factor];have h:0<t:=ht.1;exact div_pos (pow_pos (r_bound hx ht).1 _) (by positivity)
theorem E_antitone {x:ℝ}(hx:0<x):Antitone (fun n=>E n x):=by
  apply antitone_nat_of_succ_le;intro n
  apply integral_mono_ae (point_int (n+1) hx) (point_int n hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have u:=r_bound hx ht;have hp:0<t:=ht.1
  rw [factor,factor,pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have b:1/(1+x)≤1:=by rw [div_le_one (by positivity)];linarith
  exact mul_le_of_le_one_right (pow_nonneg u.1.le _) (u.2.trans b)
theorem E_bound (n:ℕ){x:ℝ}(hx:0<x):E n x≤(1/(1+x))^n*(1/x):=by
  have e:∫_t,(1/(1+x))^n*(1/x) ∂mu=(1/(1+x))^n*(1/x):=by simp [mu,I,Real.volume_Ioo]
  rw [←e];apply integral_mono_ae (point_int n hx) (MellinInversionLegendre.ci continuousOn_const)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hp:0<t:=ht.1;have b:=r_bound hx ht
  rw [factor,div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_left₀ b.1.le b.2 n) (one_div_le_one_div_of_le hx (by linarith)) (by positivity) (by positivity)
theorem E_limit {x:ℝ}(hx:0<x):Tendsto (fun n=>E n x) atTop (𝓝 0):=by
  apply squeeze_zero (fun n=>(E_pos n hx).le) (fun n=>E_bound n hx)
  have d:1/(1+x)<1:=by rw [div_lt_one (by positivity)];linarith
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤1/(1+x) by positivity) d).mul_const (1/x)
#print axioms simple
#print axioms E_limit
end
end AdS4CFT3.MellinLoopRegge
