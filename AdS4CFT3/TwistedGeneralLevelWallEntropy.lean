import AdS4CFT3.TwistedGeneralLevelWallMass
import AdS4CFT3.TwistedVacuumWallEntropy
/-! Fixed positive level preserves subextensive logarithmic wall entropy. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
theorem level_row_entropy_upper {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i:Fin N):
    max 0 (Real.log (1/wallMargin w i))≤Real.log ((N:ℝ)+1)+wallConstant+(if wallMargin w i≤wallCut N then (K:ℝ)*|rpart w i|/2 else 0):=by
  let e:=wallMargin w i;have ep:0<e:=level_wallMargin_pos S i
  have p:0<(N:ℝ)+1:=by positivity
  have ln:0≤Real.log ((N:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have cp:0≤wallConstant:=add_nonneg (div_nonneg wallSlope_pos.le (by norm_num)) (Real.log_nonneg (by norm_num))
  change max 0 (Real.log (1/e))≤_+(if e≤wallCut N then _ else _)
  split_ifs with h
  · have n0:0≤(N:ℝ):=Nat.cast_nonneg N
    have norm:(N:ℝ)*e≤1:=by change e≤1/((N:ℝ)+1) at h;have hh:=(le_div_iff₀ p).1 h;linarith
    have v:=mul_le_mul_of_nonneg_right norm wallSlope_pos.le
    have cap:=level_diagonal_margin_cost kp S i;change Real.log (1/e)≤(K:ℝ)*|rpart w i|/2+(N:ℝ)*wallSlope*e/2+Real.log 2 at cap
    apply max_le;positivity
    unfold wallConstant;linarith
  · rw [add_zero];apply max_le (add_nonneg ln cp)
    have eh:1/((N:ℝ)+1)<e:=lt_of_not_ge h
    have en:1/e≤(N:ℝ)+1:=(div_le_iff₀ ep).2 (by have t:=(div_lt_iff₀ p).1 eh;linarith)
    exact (Real.log_le_log (by positivity) en).trans (le_add_of_nonneg_right cp)
theorem level_wall_entropy_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(hN:0<N):
    wallEntropy w/((N:ℝ)*Real.sqrt N)≤(Real.log ((N:ℝ)+1)+wallConstant)/Real.sqrt N+sqrt (K:ℝ)*levelWallRadiusMass K w (wallCut N)/2:=by
  let u:=Real.sqrt (N:ℝ)
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have up:0<u:=by dsimp [u];positivity
  let f:=fun i=>if wallMargin w i≤wallCut N then |levelRadialX K w i| else 0
  have one(i:Fin N):(if wallMargin w i≤wallCut N then (K:ℝ)*|rpart w i|/2 else 0)=(sqrt (K:ℝ)*u/2)*f i:=by
    dsimp [f];split_ifs
    · unfold levelRadialX levelWidth;change _=sqrt (K:ℝ)*u/2*|rpart w i/(u/sqrt (K:ℝ))|
      have sk:0<sqrt (K:ℝ):=sqrt_pos.mpr (by exact_mod_cast kp)
      rw [abs_div,abs_of_pos (div_pos up sk)];field_simp [up.ne',sk.ne']
      rw [Real.sq_sqrt (by positivity : 0≤(K:ℝ))];ring
    · ring
  have s:=sum_le_sum (s:=univ) (fun i _=>level_row_entropy_upper kp S i)
  simp only [one,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  change wallEntropy w/((N:ℝ)*u)≤(Real.log ((N:ℝ)+1)+wallConstant)/u+sqrt (K:ℝ)*((∑i,f i)/(N:ℝ))/2
  apply (div_le_iff₀ (mul_pos np up)).mpr;apply s.trans_eq;field_simp [np.ne',up.ne'] <;>ring
theorem level_actual_wall_entropy (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):
    Tendsto (fun N=>wallEntropy (w N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  have hz:Tendsto (fun N:ℕ=>wallConstant/Real.sqrt N) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have x:=(((level_shrinking_wall_radial_mass K kp w S wallCut wallCut_vanishes).const_mul (sqrt (K:ℝ))).div_const 2)
  have lim:=((log_rank_over_sqrt.add hz).add x)
  simp only [mul_zero,add_zero,zero_div,←add_div] at lim
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (wall_entropy_nonneg _) (by positivity))) _ lim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N np;exact level_wall_entropy_bound kp (S N) np

#print axioms level_actual_wall_entropy
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
