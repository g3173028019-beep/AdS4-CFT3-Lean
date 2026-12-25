import AdS4CFT3.EdgeBirthdayEstimate
import Mathlib.Data.Nat.Choose.Cast
/-! # The first simultaneous rank–imaginary-source transition of the canonical model
At N/√T→γ, finitely many overlapping occupation profiles survive in the
partition function. The independent-links approximation here is a theorem
with vanishing error, not an exchange of two previously known limits. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Birthday
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter Edge.Virial
open scoped Topology
lemma all_bound {k:ℕ}(hk:0<k)(n:ℕ)(a:ℝ){T:ℝ}(hT:1≤T):
    |J k n a T/U T^n-(1-chance k a T)^(n.choose 2)|≤pairs n*(4*(n:ℝ))*bound k a T^2:=by
  match n with
  | 0=>have h:=zero_defect k a T;simp only [defect,pow_zero] at h;have hj:J k 0 a T=1:=by linarith
       simp [hj,pairs]
  | 1=>simp [J,one_shape,pairs,(U_pos hT).ne']
  | n+2=>simpa only [Nat.cast_add,Nat.cast_ofNat] using canonical_bound hk n a hT
lemma ratio_limit {k:ℕ}(hk:0<k)(a c:ℝ)(N:ℕ→ℕ)(τ:ℕ→ℝ)(hτ:Tendsto τ atTop atTop)
    (hN:Tendsto (fun j=>(N j:ℝ)/τ j) atTop (𝓝 0))
    (hq:Tendsto (fun j=>pairs (N j)/τ j) atTop (𝓝 c)):
    Tendsto (fun j=>J k (N j) a (τ j)/U (τ j)^(N j)) atTop (𝓝 (exp (-(k*length a)*c))):=by
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have ht:=hτ.eventually (eventually_gt_atTop (0:ℝ))
  have hPL:Tendsto (fun j=>(pairs (N j))*log (1-chance k a (τ j))) atTop (𝓝 (-(k*length a)*c)):=by
    have h:=hq.mul ((log_single hk' a).comp hτ)
    rw [mul_comm c] at h;apply h.congr';filter_upwards [ht] with j hj
    change (pairs (N j)/τ j)*(τ j*log (1-chance k a (τ j)))=_;field_simp
  have hPow:Tendsto (fun j=>(1-chance k a (τ j))^((N j).choose 2)) atTop (𝓝 (exp (-(k*length a)*c))):=by
    apply hPL.rexp.congr';filter_upwards [((small_pair hk' a).comp hτ).eventually_lt_const zero_lt_one] with j hj
    change chance k a (τ j)<1 at hj
    change exp (((N j).choose 2:ℕ)*log (1-chance k a (τ j)))=_
    rw [←log_pow,exp_log (pow_pos (sub_pos.mpr hj) _)]
  have hbound:Tendsto (fun j=>pairs (N j)*(4*(N j:ℝ))*bound k a (τ j)^2) atTop (𝓝 0):=by
    have h:=(hq.mul hN).mul (((scaled_bound k a).comp hτ).pow 2) |>.const_mul 4
    simp only [mul_zero,zero_mul] at h
    apply h.congr';filter_upwards [ht] with j hj
    change 4*((pairs (N j)/τ j*((N j:ℝ)/τ j))*(τ j*bound k a (τ j))^2)=_;field_simp <;> ring
  have hd:Tendsto (fun j=>J k (N j) a (τ j)/U (τ j)^(N j)-(1-chance k a (τ j))^((N j).choose 2)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ hbound
    filter_upwards [hτ.eventually (eventually_ge_atTop (1:ℝ))] with j hj
    exact all_bound hk (N j) a hj
  simpa only [zero_add,sub_add_cancel] using hd.add hPow
lemma sites_limit (N:ℕ→ℕ)(τ:ℕ→ℝ)(hτ:Tendsto τ atTop atTop)(hN:Tendsto (fun j=>(N j:ℝ)/τ j) atTop (𝓝 0)):
    Tendsto (fun j=>U (τ j)^(N j)) atTop (𝓝 1):=by
  have h:=hN.mul (log_U.comp hτ)
  rw [zero_mul] at h
  have hlog:Tendsto (fun j=>(N j:ℝ)*log (U (τ j))) atTop (𝓝 0):=by
    apply h.congr';filter_upwards [hτ.eventually (eventually_gt_atTop (0:ℝ))] with j hj
    change (N j:ℝ)/τ j*(τ j*log (U (τ j)))=_;field_simp
  have hp:=hlog.rexp;rw [exp_zero] at hp
  apply hp.congr';filter_upwards [hτ.eventually (eventually_ge_atTop (1:ℝ))] with j hj
  change exp ((N j:ℝ)*log (U (τ j)))=_;rw [←log_pow,exp_log (pow_pos (U_pos hj) _)]
lemma sqrt_regime (N:ℕ→ℕ)(τ:ℕ→ℝ)(γ:ℝ)(hτ:Tendsto τ atTop atTop)(hγ:Tendsto (fun j=>(N j:ℝ)/sqrt (τ j)) atTop (𝓝 γ)):
    Tendsto (fun j=>(N j:ℝ)/τ j) atTop (𝓝 0) ∧ Tendsto (fun j=>pairs (N j)/τ j) atTop (𝓝 (γ^2/2)):=by
  have ht:=hτ.eventually (eventually_gt_atTop (0:ℝ))
  have hN:Tendsto (fun j=>(N j:ℝ)/τ j) atTop (𝓝 0):=by
    apply (hγ.div_atTop (tendsto_sqrt_atTop.comp hτ)).congr'
    filter_upwards [ht] with j hj;change (N j:ℝ)/sqrt (τ j)/sqrt (τ j)=_;rw [div_div,←sq,sq_sqrt hj.le]
  refine ⟨hN,?_⟩
  have h:=((hγ.pow 2).sub hN).div_const 2
  rw [sub_zero] at h;apply h.congr';filter_upwards [ht] with j hj
  change (((N j:ℝ)/sqrt (τ j))^2-(N j:ℝ)/τ j)/2=pairs (N j)/τ j
  rw [div_pow,sq_sqrt hj.le,pairs,Nat.cast_choose_two];field_simp <;> ring
/-- Simultaneous N/√T→γ crossover of the ORIGINAL Abel-regularized partition. -/
theorem canonical_crossover {k:ℕ}(hk:0<k)(m γ:ℝ)(N:ℕ→ℕ)(τ:ℕ→ℝ)
    (hτ:Tendsto τ atTop atTop)(hγ:Tendsto (fun j=>(N j:ℝ)/sqrt (τ j)) atTop (𝓝 γ)):
    Tendsto (fun j=>normalized k (N j) m (τ j)/coeff k (N j) (LDP.a m)) atTop
      (𝓝 (exp (-(k*length (LDP.a m))*γ^2/2))):=by
  let a:=LDP.a m
  obtain ⟨hN,hq⟩:=sqrt_regime N τ γ hτ hγ
  have hr:=ratio_limit hk a (γ^2/2) N τ hτ hN hq
  have hh:=hr.mul (sites_limit N τ hτ hN)
  rw [mul_one,show -(k*length a)*(γ^2/2)= -(k*length a)*γ^2/2 by ring] at hh
  apply hh.congr';filter_upwards [hτ.eventually (eventually_ge_atTop (1:ℝ))] with j hj
  change J k (N j) a (τ j)/U (τ j)^N j*U (τ j)^N j=_
  rw [from_source hk _ hj];change _=coeff k (N j) a*J k (N j) a (τ j)/coeff k (N j) a
  field_simp [(U_pos hj).ne',(coeff_pos hk (N j) a).ne']
end AdS4CFT3.MassGas.Edge.Birthday
