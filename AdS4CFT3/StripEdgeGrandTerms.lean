import AdS4CFT3.StripEdgeDomain
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Uniform-in-rank edge estimates for the original grand canonical gas
The fugacity is z/T=z(1−w); no uniform w-edge statement at a fixed
geometric large-N saddle is assumed. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Grand
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def intensity (k:ℕ) (m z:ℝ):=z/(2*π*(k:ℝ)*cosh (LDP.a m))
def term (k n:ℕ) (m z T:ℝ) (f:Vec n→ℝ):=
  (z/T)^n*(Mixed.sourceZ k n m (Complex.I*w T)).re*expect k n m T f
def power (u:ℝ) (n:ℕ):=u^n/(n.factorial:ℝ)
def moment (n:ℕ)(f:Vec n→ℝ):=∫y:Vec n,f y*limitD y
lemma pos_rate {k:ℕ} (hk:0<k) (m:ℝ) {z:ℝ} (hz:0≤z):0 ≤ intensity k m z:=div_nonneg hz (by positivity)
lemma shape_pos {k:ℕ} (hk:0<k) (n:ℕ) {T:ℝ} (hT:1≤T) (a:ℝ):0<(∫y:Vec n,shape k a T y):=by
  have ht:0<T:=by linarith
  have hp:=div_pos (Mixed.Zpos hk (admissible hT) a n) (pow_pos ht n)
  rw [partition_chart hk n ht] at hp
  exact pos_of_mul_pos_right hp (coeff_pos hk n a).le
lemma chart_term {k:ℕ} (hk:0<k) (n:ℕ) (m z:ℝ) {T:ℝ} (hT:1≤T) (f:Vec n→ℝ):
    term k n m z T f=power (intensity k m z) n*∫y:Vec n,f y*shape k (LDP.a m) T y:=by
  let a:=LDP.a m
  have ht:0<T:=by linarith
  have hw:=admissible hT
  unfold term;rw [Mixed.source_eq hk n m (by simpa [Complex.mul_im] using hw),Mixed.positive_fredholm hk,Complex.ofReal_re,expectation_chart hk n hT]
  change (z/T)^n*Mixed.Z (w T) a k n*((∫y:Vec n,f y*shape k a T y)/(∫y:Vec n,shape k a T y))=_
  rw [show (z/T)^n*Mixed.Z (w T) a k n=z^n*(Mixed.Z (w T) a k n/T^n) by rw [div_pow];ring,partition_chart hk n ht]
  have he:z^n*coeff k n a=power (intensity k m z) n:=by unfold coeff power intensity;dsimp [a];rw [←mul_div_assoc,←mul_pow,←div_eq_mul_inv]
  rw [←he];field_simp [(shape_pos hk n hT a).ne'] <;> ring
lemma term_limit {k:ℕ} (hk:0<k) (n:ℕ) (m z:ℝ) (f:Vec n→ℝ)
    (hf:Measurable f) {C:ℝ} (hC:∀y,|f y|≤C):
    Tendsto (fun T=>term k n m z T f) atTop (𝓝 (power (intensity k m z) n*moment n f)):=by
  apply ((integral_test hk n (LDP.a m) f hf hC).const_mul (power (intensity k m z) n)).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;exact (chart_term hk n m z hT f).symm
lemma bound {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {z T:ℝ} (hz:0≤z) (hT:1≤T) (f:Vec n→ℝ)
    {C:ℝ} (hC:∀y,|f y|≤C):
    ‖term k n m z T f‖≤C*power ((intensity k m z)*(∫y:ℝ,env y)) n:=by
  have hc:0≤C:=(abs_nonneg _).trans (hC 0)
  have hp:0≤power (intensity k m z) n:=div_nonneg (pow_nonneg (pos_rate hk m hz) _) (by positivity)
  have hbound(y:Vec n):‖f y*shape k (LDP.a m) T y‖≤C*envelope y:=by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (shape_bounds k _ hT y).1]
    exact mul_le_mul (hC y) (shape_bounds k _ hT y).2 (shape_bounds k _ hT y).1 hc
  have H:=norm_integral_le_of_norm_le ((envelope_int n).const_mul C) (Eventually.of_forall hbound)
  rw [integral_const_mul] at H
  have hM:(∫y:Vec n,envelope y)=(∫y:ℝ,env y)^n:=by unfold envelope;rw [integral_fintype_prod_volume_eq_pow,Fintype.card_fin]
  rw [hM] at H
  rw [chart_term hk n m z hT,norm_mul,Real.norm_of_nonneg hp]
  apply (mul_le_mul_of_nonneg_left H hp).trans_eq
  unfold power;rw [mul_pow];ring
lemma series (x:ℝ):(∑'n:ℕ,power x n)=exp x:=by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div];rfl
end AdS4CFT3.MassGas.Edge.Grand
