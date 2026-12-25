import AdS4CFT3.EdgeBirthdayRecursion
/-! # Nonasymptotic comparison of all collision links to independent rare events -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Birthday
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter Edge.Virial
open scoped Topology
theorem graph_estimate {n:ℕ}{k T:ℝ}(hk:0<k)(hT:1≤T)(a:ℝ)(s:Finset (Link (n+2)))(hs:s⊆edges (n+2)):
    |P k a T s-(1-chance k a T)^s.card|≤(s.card:ℝ)*(4*(n+2:ℕ))*bound k a T^2:=by
  classical
  let p:=chance k a T
  let c:ℝ:=(4*(n+2:ℕ))*bound k a T^2
  have hp:=chance_bounds hk hT a
  have hr:|1-p|≤1:=by rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)];exact sub_le_self _ hp.1
  have hbase:P (n:=n+2) k a T ∅=1:=by letI:=probability (n+2) hT;simp [P,K]
  change |P k a T s-(1-p)^s.card|≤(s.card:ℝ)*(4*(n+2:ℕ))*bound k a T^2
  induction s using Finset.induction_on with
  | empty=>simp [hbase]
  | @insert e s he ih=>
    have eh:e∈edges (n+2):=hs (Finset.mem_insert_self ..)
    have sh:s⊆edges (n+2):=fun d hd=>hs (Finset.mem_insert_of_mem hd)
    have h1:=insert_error hk hT a eh sh he
    have h2:=ih sh
    have d:((near e s).card:ℝ)≤(4*(n+2:ℕ):ℝ):=by exact_mod_cast near_card e s
    have hstep:|P k a T (insert e s)-(1-p)*P k a T s|≤c:=h1.trans (mul_le_mul_of_nonneg_right d (sq_nonneg _))
    rw [Finset.card_insert_of_notMem he,pow_succ]
    calc
      _ = |(P k a T (insert e s)-(1-p)*P k a T s)+(1-p)*(P k a T s-(1-p)^s.card)|:=by congr 1;ring
      _ ≤ |P k a T (insert e s)-(1-p)*P k a T s|+|1-p| * |P k a T s-(1-p)^s.card|:=by simpa only [abs_mul] using abs_add_le (P k a T (insert e s)-(1-p)*P k a T s) ((1-p)*(P k a T s-(1-p)^s.card))
      _ ≤ c+(s.card:ℝ)*(4*(n+2:ℕ))*bound k a T^2:=add_le_add hstep ((mul_le_of_le_one_left (abs_nonneg _) hr).trans h2)
      _ = _ := by unfold c;push_cast;ring
lemma all_links (k n:ℕ)(a:ℝ){T:ℝ}(hT:1≤T):
    P k a T (edges n)=J k n a T/U T^n:=by
  rw [P,raw_law _ hT];unfold E W J;congr 1
  exact integral_congr_ae (.of_forall fun x=>(shape_edges k a T x).symm)
theorem canonical_bound {k:ℕ}(hk:0<k)(n:ℕ)(a:ℝ){T:ℝ}(hT:1≤T):
    |J k (n+2) a T/U T^(n+2)-(1-chance k a T)^((n+2).choose 2)|≤pairs (n+2)*(4*(n+2:ℕ))*bound k a T^2:=by
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  simpa only [all_links k _ a hT,edges_card,pairs] using graph_estimate hk' hT a (edges (n+2)) (fun _ h=>h)
lemma scaled_pair {k:ℝ}(hk:0<k)(a:ℝ):
    Tendsto (fun T:ℝ=>T*chance k a T) atTop (𝓝 (k*length a)):=by
  have h:=(two_body_weight hk a).div (U_limit.pow 2) (by norm_num)
  simp only [one_pow,div_one] at h
  apply h.congr;intro T;change (T*lost k a T)/U T^2=T*chance k a T;unfold chance;ring
lemma scaled_bound (k a:ℝ):
    Tendsto (fun T:ℝ=>T*bound k a T) atTop (𝓝 (k*(2*length a))):=by
  have h:=(tendsto_const_nhds (x:=k*(2*length a))).div U_limit one_ne_zero
  rw [div_one] at h;apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  
  change (k*(2*length a))/U T=T*bound k a T;unfold bound cutoff;field_simp
lemma small_pair {k:ℝ}(hk:0<k)(a:ℝ):Tendsto (chance k a) atTop (𝓝 0):=by
  apply ((scaled_pair hk a).div_atTop tendsto_id).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT;change T*chance k a T/T=_;field_simp
lemma log_single {k:ℝ}(hk:0<k)(a:ℝ):
    Tendsto (fun T:ℝ=>T*log (1-chance k a T)) atTop (𝓝 (-(k*length a))):=by
  have hq:Tendsto (fun T:ℝ=>1-chance k a T) atTop (𝓝 1):=by simpa only [sub_zero] using (small_pair hk a).const_sub 1
  have hp:Tendsto (fun T:ℝ=>T*((1-chance k a T)-1)) atTop (𝓝 (-(k*length a))):=by
    apply (scaled_pair hk a).neg.congr;intro T;ring
  have H:=scaled_function log (differentiableAt_log one_ne_zero) hq hp
  simpa only [log_one,sub_zero,Real.deriv_log,inv_one,mul_one] using H
lemma log_U:Tendsto (fun T:ℝ=>T*log (U T)) atTop (𝓝 0):=by
  simpa only [log_one,sub_zero,zero_mul] using scaled_function log (differentiableAt_log one_ne_zero) U_limit one_no_linear
end AdS4CFT3.MassGas.Edge.Birthday
