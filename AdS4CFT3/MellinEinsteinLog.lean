import AdS4CFT3.MellinInversionSequence
/-! # The logarithmic (pure-supergravity) crossed-channel master integral
A unit-square Feynman parameter and the already established positive
resolvent reduce it to a telescoping Basel difference. For k>0 all zeta
constants cancel: the result is H_k^(2)/k. -/
namespace AdS4CFT3.MellinEinsteinLog
open Real MeasureTheory Filter Set Finset MellinInversionZeta MellinInversionResolvent
open MellinInversionFubini (mono flip_pos)
noncomputable section
local instance : SFinite mu:=by unfold mu;infer_instance
local instance : SFinite nu:=by unfold nu;infer_instance
def term (k n:ℕ):ℝ:=let a:ℝ:=n+k+1;let b:ℝ:=n+1;1/(a^2*b)+1/(a*b^2)
theorem total (k:ℕ)(hk:0<k):HasSum (term k) ((H k:ℝ)/k):=by
  have e:=((tail 0).sub (tail k)).div_const (k:ℝ)
  convert! e.congr_fun (g:=term k) ?_ using 1
  · simp [H]
  · intro n;unfold term zeta;push_cast;have hp:0<(k:ℝ):=by exact_mod_cast hk
    field_simp <;>ring
def K (k:ℕ)(p:ℝ×ℝ):ℝ:=p.1^k*(-log p.1-log p.2)/(1-p.1*p.2)
def G (k n:ℕ)(p:ℝ×ℝ):ℝ:=(p.1^(n+k)*(-log p.1))*p.2^n+p.1^(n+k)*(p.2^n*(-log p.2))
theorem summableG (k:ℕ)(p:ℝ×ℝ)(ht:p.1∈I)(hy:p.2∈I):HasSum (fun n=>G k n p) (K k p):=by
  have ht':0<p.1:=ht.1;have hy':0<p.2:=hy.1;have r:p.1*p.2<1:=by nlinarith [mul_pos ht' (sub_pos.mpr hy.2),ht.2]
  have H:=(hasSum_geometric_of_lt_one (by positivity:0≤p.1*p.2) r).mul_left (p.1^k*(-log p.1-log p.2))
  convert! H.congr_fun (g:=fun n=>G k n p) ?_ using 1
  intro n;unfold G;rw [pow_add,mul_pow];ring
theorem gi (k n:ℕ):Integrable (G k n) (mu.prod mu):=
  ((int_logpow (n+k)).mul_prod (int_pow n)).add ((int_pow (n+k)).mul_prod (int_logpow n))
theorem value (k n:ℕ):∫p,G k n p ∂mu.prod mu=term k n:=by
  unfold G;rw [integral_add ((int_logpow (n+k)).mul_prod (int_pow n)) ((int_pow (n+k)).mul_prod (int_logpow n))]
  rw [integral_prod_mul (fun t:ℝ=>t^(n+k)*(-log t)) (fun y:ℝ=>y^n),integral_prod_mul (fun t:ℝ=>t^(n+k)) (fun y:ℝ=>y^n*(-log y)),simple,simple,logarithm,logarithm]
  unfold term;push_cast;field_simp <;>ring
theorem posG (k n:ℕ)(p:ℝ×ℝ)(ht:p.1∈I)(hy:p.2∈I):0≤G k n p:=by
  have t:=ht.1;have y:=hy.1;have at':0≤-log p.1:=neg_nonneg.mpr (log_nonpos ht.1.le ht.2.le)
  have ay':0≤-log p.2:=neg_nonneg.mpr (log_nonpos hy.1.le hy.2.le);unfold G;positivity
theorem square (k:ℕ)(hk:0<k):∫p,K k p ∂mu.prod mu=(H k:ℝ)/k:=by
  have normG (n:ℕ):(∫p,‖G k n p‖ ∂mu.prod mu)=term k n:=by
    rw [←value];apply integral_congr_ae;filter_upwards [MellinInversionSquare.good] with p hp
    exact norm_of_nonneg (posG k n p hp.1 hp.2)
  have su:Summable (fun n=>∫p,‖G k n p‖ ∂mu.prod mu):=by simpa only [normG] using (total k hk).summable
  have e:=integral_tsum_of_summable_integral_norm (gi k) su
  simp only [value,(total k hk).tsum_eq] at e
  rw [e];apply integral_congr_ae;filter_upwards [MellinInversionSquare.good] with p hp
  exact (summableG k p hp.1 hp.2).tsum_eq.symm
theorem hp (k:ℕ)(hk:0<k):0<(H k:ℝ)/k:=by
  have h:0<H k:=by
    unfold H;apply sum_pos' (fun _ _=>by positivity)
    exact ⟨1,Finset.mem_range.mpr (by omega),by norm_num⟩
  have h':0<(H k:ℝ):=by exact_mod_cast h
  have k':0<(k:ℝ):=by exact_mod_cast hk
  positivity
def logker (x:ℝ):=log (1+x)/x
theorem rep {x:ℝ}(hx:0<x):∫y,1/(1+x*y) ∂mu=logker x:=by
  have d (y:ℝ)(hy:y∈Icc (0:ℝ) 1):HasDerivAt (fun y=>log (1+x*y)/x) (1/(1+x*y)) y:=by
    have y0:=hy.1;have p:0<1+x*y:=by positivity
    have e:=(((hasDerivAt_const y 1).add ((hasDerivAt_id y).const_mul x)).log p.ne').div_const x
    convert! e using 1;simp only [Pi.add_apply,id_eq,zero_add,mul_one];field_simp <;>ring
  unfold mu I;rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy=>d y (by simpa [Set.uIcc_of_le zero_le_one] using hy))
      ((by fun_prop (disch:=intro y hy;have a:0≤y:=(Set.uIcc_of_le (show (0:ℝ)≤1 by norm_num) ▸ hy).1;positivity):ContinuousOn (fun y:ℝ=>1/(1+x*y)) (Set.uIcc 0 1)).intervalIntegrable)]
  simp [logker]
def logMoment (k:ℕ)(x:ℝ):=mono k x*logker x
theorem integral (k:ℕ)(hk:0<k):∫x,logMoment k x ∂nu=(H k:ℝ)/k:=by
  let a (p:ℝ×ℝ)(x:ℝ):=p.1^k*f p.1 p.2 x
  have hi:Integrable (K k) (mu.prod mu):=by by_contra bad;have e:=square k hk;rw [integral_undef bad] at e;exact (hp k hk).ne' e.symm
  have h:=flip_pos (μ:=mu.prod mu) (ν:=nu) a _ (by unfold a f;fun_prop) hi (by
    filter_upwards [MellinInversionSquare.good] with p h
    have ht:0<p.1:=h.1.1;have hs:0<p.2:=h.2.1
    have b:p.1*p.2<1:=by nlinarith [mul_pos ht (sub_pos.mpr h.2.2),h.1.2]
    refine ⟨(int_f ht hs b).const_mul _,?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;have x':0<x:=hx;unfold a f;positivity
    · unfold a;rw [integral_const_mul,MellinInversionResolvent.integral ht hs b];unfold K;ring)
  rw [←square k hk,h.symm];apply integral_congr_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have eq:(fun p=>a p x)=fun p:ℝ×ℝ=>(p.1^k/(x+p.1))*(1/(1+x*p.2)):=by funext p;unfold a f;rw [mul_comm p.2 x];simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [eq,integral_prod_mul (fun t:ℝ=>t^k/(x+t)) (fun y:ℝ=>1/(1+x*y)),logMoment,mono,rep hx]
theorem integrable (k:ℕ)(hk:0<k):Integrable (logMoment k) nu:=by
  by_contra bad;have h:=integral k hk;rw [integral_undef bad] at h;exact (hp k hk).ne' h.symm
#print axioms integral
end
end AdS4CFT3.MellinEinsteinLog
