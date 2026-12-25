import AdS4CFT3.HorizonShearPhysical
/-! # Uniform, quantitative source and flux traces of the regular odd solution -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval Topology
namespace AdS4CFT3.Planar.Hor.OddK
open SoundK
def avg(s K:ℝ):=∫v in (0:ℝ)..1,field s K v
lemma f_diff{s t K J u:ℝ}(hs:1≤s)(ht:1≤t)(hk:allowed K)(hj:allowed J)(hu:u∈Icc (0:ℝ) 1):
 ‖field s K u-field t J u‖≤16*Real.exp 8*(‖s-t‖+‖K-J‖):=by
  let v:DC.Dom:=⟨u,hu⟩
  calc _=‖(Z s K-Z t J) v‖:=by change ‖field s K (v:ℝ)-field t J (v:ℝ)‖=‖Z s K v-Z t J v‖;rw[chart hs hk v,chart ht hj v]
       _≤_:=((Z s K-Z t J).norm_coe_le_norm v).trans (Zchange hs ht hk hj)
lemma avg_norm{s K:ℝ}(hs:1≤s)(hk:allowed K):‖avg s K‖≤2*Real.exp 8:=by
  have d:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=field s K) (C:=2*Real.exp 8) (a:=(0:ℝ)) (b:=1) (fun v hv=>by
     have h:uIcc (0:ℝ) 1=Icc (0:ℝ) 1:=uIcc_of_le zero_le_one
     exact (field_bound hs hk (h ▸ uIoc_subset_uIcc hv)).trans (Zbound hs hk))
  simpa [avg] using d
lemma avg_diff{s t K J:ℝ}(hs:1≤s)(ht:1≤t)(hk:allowed K)(hj:allowed J):
 ‖avg s K-avg t J‖≤16*Real.exp 8*(‖s-t‖+‖K-J‖):=by
  unfold avg;rw [←intervalIntegral.integral_sub ((fieldC hs hk).intervalIntegrable_of_Icc zero_le_one) ((fieldC ht hj).intervalIntegrable_of_Icc zero_le_one)]
  have d:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>field s K v-field t J v) (a:=(0:ℝ)) (b:=1) (fun v hv=>f_diff hs ht hk hj (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hv))
  simpa using d
lemma mom0(s K:ℝ):mom s K 0= -Green.tail s (profile K (H s K)) 0:=by simp [mom,Green.flux,plus,DC.depth,Master.ff]
lemma profile_value(s K:ℝ)(u:DC.Dom):profile K (H s K) u=(K-3*(u:ℝ))*Z s K u:=by change (K-3*(u:ℝ))*H s K u/weight u=(K-3*(u:ℝ))*(H s K u/weight u);ring
lemma profile_diff{s t K J:ℝ}(hk:allowed K):
 ‖profile K (H s K)-profile J (H t J)‖≤7*‖Z s K-Z t J‖+‖K-J‖*‖Z t J‖:=by
  apply (ContinuousMap.norm_le _ (by positivity)).2;intro u
  change ‖profile K (H s K) u-profile J (H t J) u‖≤_
  rw[profile_value,profile_value,show (K-3*(u:ℝ))*Z s K u-(J-3*(u:ℝ))*Z t J u=(K-3*(u:ℝ))*(Z s K u-Z t J u)+(K-J)*Z t J u by ring]
  apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (potential_bound hk u) ((Z s K-Z t J).norm_coe_le_norm u) (norm_nonneg _) (by norm_num)) (mul_le_mul_of_nonneg_left ((Z t J).norm_coe_le_norm _) (norm_nonneg _))
lemma tail_diff{s t:ℝ}(hs:1≤s)(ht:1≤t)(Y W:X):
  ‖Green.tail s Y 0-Green.tail t W 0‖≤‖Y-W‖+‖s-t‖*‖W‖:=by
  unfold Green.tail;rw [←intervalIntegral.integral_sub (Green.eint (by linarith) _ ..) (Green.eint (by linarith) _ ..)]
  have d:=intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun p=>decay s (dep p)*Green.atom Y p-decay t (dep p)*Green.atom W p) (C:=‖Y-W‖+‖s-t‖*‖W‖) (a:=(0:ℝ)) (b:=1) (fun v _=>by
      have e:decay s (dep v)*Green.atom Y v-decay t (dep v)*Green.atom W v=
        decay s (dep v)*Green.atom (Y-W) v+(decay s (dep v)-decay t (dep v))*Green.atom W v:=by
          by_cases h:v=1 <;> simp [Green.atom,h] <;> ring
      rw [e];apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
      apply add_le_add
      · have k:=decay_le (show 0≤s by linarith) (dep_pos v)
        rw [Real.norm_eq_abs,abs_of_pos (show 0<decay s (dep v) from Real.exp_pos _)]
        simpa using mul_le_mul k (Green.atom_le (Y-W) v) (norm_nonneg _) zero_le_one
      · exact mul_le_mul (decay_lip hs ht (dep_pos v)) (Green.atom_le W v) (norm_nonneg _) (norm_nonneg _))
  simpa using d
lemma mom0_norm{s K:ℝ}(hs:1≤s)(hk:allowed K):‖mom s K 0‖≤14*Real.exp 8:=by
  have m:=mom_bound (u:=0) hs hk (by norm_num);linarith [Zbound hs hk]
theorem mom0_diff{s t K J:ℝ}(hs:1≤s)(ht:1≤t)(hk:allowed K)(hj:allowed J):
 ‖mom s K 0-mom t J 0‖≤130*Real.exp 8*(‖s-t‖+‖K-J‖):=by
  rw [mom0,mom0,neg_sub_neg,norm_sub_rev];apply (tail_diff hs ht _ _).trans
  have Z:=Zbound ht hj;have W:‖profile J (H t J)‖≤14*Real.exp 8:=by linarith [profile_norm ht hj]
  calc _ ≤ (7*(16*Real.exp 8*(‖s-t‖+‖K-J‖))+‖K-J‖*(2*Real.exp 8))+‖s-t‖*(14*Real.exp 8):=by
         apply add_le_add _ (mul_le_mul_of_nonneg_left W (norm_nonneg _))
         apply (profile_diff hk).trans;gcongr;exact Zchange hs ht hk hj
       _ ≤ _:=by nlinarith [mul_nonneg (Real.exp_pos 8).le (norm_nonneg (s-t)),mul_nonneg (Real.exp_pos 8).le (norm_nonneg (K-J))]
end AdS4CFT3.Planar.Hor.OddK
