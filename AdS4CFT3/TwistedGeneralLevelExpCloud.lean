import AdS4CFT3.TwistedGeneralLevelPositionPairs
import AdS4CFT3.TwistedVacuumExpCloud
/-! General-level exponential bounds on actual microscopic radial crowd. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Filter
open scoped Topology
def levelScaleV (K N:ℕ):ℝ:=(N:ℝ)*(K:ℝ)*levelWidth K N
def levelCloudBound (K:ℕ)(a:ℝ):ℝ:=cloudFactor a*levelProbeBound K 3
theorem level_actual_exp_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(np:0<N){a:ℝ}(ap:0<a):
    (∑i,∑j,exp (-a*|rpart w i-rpart w j|))/(levelScaleV K N)≤levelCloudBound K a:=by
  have h:=div_le_div_of_nonneg_right (exp_cloud_bound (rpart w) ap) (show 0≤levelScaleV K N by unfold levelScaleV levelWidth;positivity)
  have e:=level_all_pair_bound kp S np (show 0<(3:ℝ) by norm_num)
  unfold levelPairObservable at e;simp only [one_mul] at e
  rw [mul_div_assoc] at h;apply h.trans;apply mul_le_mul_of_nonneg_left e
  unfold cloudFactor;exact div_nonneg (by norm_num) (sub_nonneg.mpr ((Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ap)).le))
theorem level_actual_total_crowd {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(np:0<N):
    (∑i,localCrowd w i)/(levelScaleV K N)≤1+levelCloudBound K 1:=by
  have H:=level_actual_exp_bound kp S np (a:=1) (by norm_num)
  simp only [neg_mul,one_mul] at H
  have nr:0<(N:ℝ):=by exact_mod_cast np
  have o:1≤sqrt (N:ℝ):=Real.one_le_sqrt.mpr (by exact_mod_cast np)
  unfold localCrowd;rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,add_div]
  apply add_le_add _ H
  have cr:0<(K:ℝ):=by exact_mod_cast kp
  have sq:1≤sqrt (K:ℝ):=Real.one_le_sqrt.mpr (by exact_mod_cast kp)
  have eq:levelScaleV K N=(N:ℝ)*sqrt N*sqrt (K:ℝ):=by unfold levelScaleV levelWidth;field_simp [show sqrt (K:ℝ)≠0 by positivity];rw [Real.sq_sqrt cr.le]
  rw [eq];apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left o nr.le,mul_le_mul_of_nonneg_left sq (by positivity : 0≤(N:ℝ)*sqrt N)]
def levelMarkExp {N:ℕ}(K:ℕ)(U:Finset (Fin N))(w:Point N):ℝ:=(∑i,∑j,if i∈U then exp (-|rpart w i-rpart w j|) else 0)/(levelScaleV K N)
theorem level_mark_exp_truncate {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(np:0<N)(U:Finset (Fin N)){R:ℝ}(rp:0≤R):
    levelMarkExp K U w≤levelMarkNeighbors K U w R+exp (-R/2)*levelCloudBound K (1/2):=by
  let d:=fun i j:Fin N=>|rpart w i-rpart w j|
  have p(i j:Fin N):(if i∈U then exp (-d i j) else 0)≤(if i∈U ∧ d i j≤R then (1:ℝ) else 0)+exp (-R/2)*exp (-(1/2)*d i j):=by
    by_cases h:i∈U
    · simp only [h,true_and,ite_true];split_ifs with q
      · have b:exp (-d i j)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _));linarith [mul_pos (exp_pos (-R/2)) (exp_pos (-(1/2)*d i j))]
      · rw [zero_add,←Real.exp_add];apply exp_le_exp.mpr;linarith
    · simp [h] <;>positivity
  have e:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>p i j))
  simp only [sum_add_distrib,←mul_sum] at e
  have h:=div_le_div_of_nonneg_right e (show 0≤levelScaleV K N by unfold levelScaleV levelWidth;positivity)
  rw [add_div,mul_div_assoc] at h
  apply h.trans;apply add_le_add le_rfl;exact mul_le_mul_of_nonneg_left (level_actual_exp_bound kp S np (by norm_num : 0<(1/2:ℝ))) (exp_pos _).le
theorem level_sparse_exp_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(U:(N:ℕ)→Finset (Fin N))(van:Tendsto (fun N=>markMass (U N)) atTop (𝓝 0)):
    Tendsto (fun N=>levelMarkExp K (U N) (w N)) atTop (𝓝 0):=by
  have decay:Tendsto (fun R:ℝ=>exp (-R/2)*levelCloudBound K (1/2)) atTop (𝓝 0):=by
    have h:Tendsto (fun R:ℝ=>-(R/2)) atTop atBot:=tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num:0<(2:ℝ)))
    simpa [neg_div] using (Real.tendsto_exp_atBot.comp h).mul_const (levelCloudBound K (1/2))
  rw [Metric.tendsto_nhds];intro ε ep;obtain ⟨R,r0,sm⟩:=((eventually_ge_atTop (0:ℝ)).and (decay.eventually_lt_const (half_pos ep))).exists
  filter_upwards [eventually_gt_atTop (0:ℕ),(level_sparse_neighbor_limit K kp w S U van r0).eventually_lt_const (half_pos ep)] with N np near
  have h:=level_mark_exp_truncate kp (S N) np (U N) r0
  have z:0≤levelMarkExp K (U N) (w N):=by apply div_nonneg _ (by unfold levelScaleV levelWidth;positivity);apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;split <;>positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z];linarith

#print axioms level_actual_total_crowd
#print axioms level_sparse_exp_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
