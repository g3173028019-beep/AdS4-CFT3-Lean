import AdS4CFT3.MellinInversionZeta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # The arctangent Stieltjes moment on the unit parameter square
After the x-resolvent integral the kernel is −log(t y²)/(1−t y²).
Expand only inside the unit square. Summability of the integrated norms is
proved by an exact odd Basel sum; hence termwise integration is justified. -/
namespace AdS4CFT3.MellinInversionSquare
open Real MeasureTheory Filter Set Finset MellinInversionZeta
noncomputable section
local instance : SFinite mu:=by unfold mu;infer_instance
def K (k:ℕ)(p:ℝ×ℝ):ℝ:=p.1^k*(-log p.1-2*log p.2)/(1-p.1*p.2^2)
def G (k n:ℕ)(p:ℝ×ℝ):ℝ:=
  (p.1^(n+k)*(-log p.1))*p.2^(2*n)+2*(p.1^(n+k)*(p.2^(2*n)*(-log p.2)))
theorem good:∀ᵐ p ∂ mu.prod mu,p.1∈I ∧ p.2∈I:=by
  have h:∀ᵐ t ∂mu,t∈I:=ae_restrict_mem measurableSet_Ioo
  have g:∀ᵐ p ∂mu.prod mu,p∈I×ˢI:=by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioo)).2
    filter_upwards [h] with t ht;filter_upwards [h] with y hy;exact ⟨ht,hy⟩
  exact g
theorem summableG (k:ℕ)(p:ℝ×ℝ)(ht:p.1∈I)(hy:p.2∈I):HasSum (fun n=>G k n p) (K k p):=by
  have ht':0<p.1:=ht.1;have hy':0<p.2:=hy.1
  have r:p.1*p.2^2<1:=by nlinarith [ht.2,hy.2,mul_pos ht' (sub_pos.mpr hy.2),mul_pos (mul_pos ht' hy') (sub_pos.mpr hy.2)]
  have H:=(hasSum_geometric_of_lt_one (by positivity :0≤p.1*p.2^2) r).mul_left (p.1^k*(-log p.1-2*log p.2))
  convert! H.congr_fun (g:=fun n=>G k n p) ?_ using 1
  intro n;unfold G;rw [pow_add,pow_mul,mul_pow];ring
theorem integrable (k n:ℕ):Integrable (G k n) (mu.prod mu):=
  ((int_logpow (n+k)).mul_prod (int_pow (2*n))).add (((int_pow (n+k)).mul_prod (int_logpow (2*n))).const_mul 2)
theorem value (k n:ℕ):∫p,G k n p ∂mu.prod mu=term k n:=by
  unfold G
  rw [integral_add ((int_logpow (n+k)).mul_prod (int_pow (2*n))) (((int_pow (n+k)).mul_prod (int_logpow (2*n))).const_mul 2),integral_const_mul]
  rw [integral_prod_mul (fun t:ℝ=>t^(n+k)*(-log t)) (fun y:ℝ=>y^(2*n)),
    integral_prod_mul (fun t:ℝ=>t^(n+k)) (fun y:ℝ=>y^(2*n)*(-log y)),simple,simple,logarithm,logarithm]
  unfold term;push_cast;field_simp <;>ring
theorem nonnegative (k n:ℕ)(p:ℝ×ℝ)(ht:p.1∈I)(hy:p.2∈I):0≤G k n p:=by
  have a:=log_nonpos ht.1.le ht.2.le;have b:=log_nonpos hy.1.le hy.2.le
  have t:=ht.1;have y:=hy.1;have at':0≤-log p.1:=neg_nonneg.mpr a;have ay':0≤-log p.2:=neg_nonneg.mpr b;unfold G;positivity
theorem square (k:ℕ):∫p,K k p ∂mu.prod mu=(π^2/3+(H k:ℝ))/(2*(k:ℝ)+1):=by
  have normG (n:ℕ):(∫p,‖G k n p‖ ∂mu.prod mu)=term k n:=by
    rw [←value];apply integral_congr_ae
    filter_upwards [good] with p hp;exact norm_of_nonneg (nonnegative k n p hp.1 hp.2)
  have summ:Summable (fun n=>∫p,‖G k n p‖ ∂mu.prod mu):=by simpa only [normG] using (total k).summable
  have e:=integral_tsum_of_summable_integral_norm (integrable k) summ
  simp only [value,(total k).tsum_eq] at e
  rw [e];apply integral_congr_ae;filter_upwards [good] with p hp
  exact (summableG k p hp.1 hp.2).tsum_eq.symm
#print axioms square
end
end AdS4CFT3.MellinInversionSquare
