import AdS4CFT3.TwistedGeneralLevelRepulsion
import AdS4CFT3.TwistedVectorLogBound
/-! Singular vector logarithm at general fixed level, with explicit
level-dependent additive cost and the original microscopic gap. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Real Finset RadialBethe
def levelVectorConst (K:ℕ):ℝ:=Real.log 2+Real.log ((K:ℝ)*repulsionC*nodeC)
theorem level_true_vector_node_comparison {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i j:Fin N)
    (hs:|rpart w i-rpart w j|≤1):
    ‖w (low i)-w (low j)‖≤nodeC*
      ‖node (apart w j-apart w i) (-|rpart w i-rpart w j|)‖:=by
  let s:=|rpart w i-rpart w j|
  let θ:=apart w j-apart w i
  let q:=‖node θ (-s)‖
  have ha:=abs_lt.mpr (angles S i);have hb:=abs_lt.mpr (angles S j)
  have hθ:|θ|≤Real.pi/2:=by unfold θ;linarith [abs_sub (apart w j) (apart w i)]
  have H:=Complex.norm_le_abs_re_add_abs_im (w (low i)-w (low j))
  have EQ: |(w (low i)-w (low j)).re|+|(w (low i)-w (low j)).im|=s+|θ|:=by
    unfold s θ rpart apart
    rw [Complex.sub_re,Complex.sub_im,abs_sub_comm (w (low i)).im (w (low j)).im]
    congr 2
    ring
  rw [EQ] at H
  have hr:=node_radial_lower θ s (by unfold s;positivity) hs
  have hA:=node_angle_lower θ s (by unfold s;positivity) hs hθ
  unfold nodeC
  calc
    _≤_:=H.trans (add_le_add hr hA)
    _=_:=by unfold θ s;ring

theorem level_vector_log_cost {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w){i j:Fin N}(hne:i≠j)
    (hs:|rpart w i-rpart w j|≤1):
    |shortLog (apart w j-apart w i) (|rpart w i-rpart w j|)| ≤ 
      levelVectorConst K+Real.log (1/repulsionE w i j)+
      Real.log (1+localCrowd w i/|(i:ℝ)-(j:ℝ)|) := by
  let E:=repulsionE w i j
  let gap:=|(i:ℝ)-(j:ℝ)|
  let D:=localCrowd w i
  let q:=‖node (apart w j-apart w i) (-|rpart w i-rpart w j|)‖
  let A:=(K:ℝ)*repulsionC*nodeC
  have ep:0<E:=level_repulsionE_pos S i j
  have e1:E≤1:=min_le_left ..
  have gp:0<gap:=by apply abs_pos.mpr;intro h;apply hne;apply Fin.ext;exact_mod_cast sub_eq_zero.mp h
  have dp:0<D:=localCrowd_pos w i
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have k1:1≤(K:ℝ):=by exact_mod_cast kp
  have ap:0<A:=by unfold A repulsionC nodeC;positivity
  have A1:1≤A:=by
    unfold A repulsionC nodeC
    have hp:1≤Real.pi:=by linarith [Real.pi_gt_three]
    have he:1≤Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      _≤(8*Real.pi*Real.exp 1):=by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr he)]
      _≤(K:ℝ)*(8*Real.pi*Real.exp 1):=le_mul_of_one_le_left (by positivity) k1
      _≤_:=le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr he) Real.pi_pos.le])
  have qpos:0<q:=by
    apply norm_pos_iff.mpr
    apply node_nonzero_radial
    intro h
    have eq:rpart w i=rpart w j:=sub_eq_zero.mp (abs_eq_zero.mp (neg_eq_zero.mp h))
    exact hne ((level_strict_radial_order kp S).injective eq)
  have q2:q≤2:=by
    unfold q node
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_real,norm_phase,mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (rpart w i-rpart w j)))]
  have hrep:=level_vector_repulsion kp S hne hs
  have comp:=level_true_vector_node_comparison S i j hs
  have H:E≤A*q*(1+D/gap):=by
    apply hrep.trans
    have H0:=mul_le_mul_of_nonneg_left comp (show 0≤(K:ℝ)*repulsionC by unfold repulsionC;positivity)
    have H1:=mul_le_mul_of_nonneg_right H0 (add_nonneg zero_le_one (div_nonneg dp.le gp.le))
    unfold A
    convert H1 using 1 <;>ring
  have F:1/q≤A*(1/E)*(1+D/gap):=by
    apply (div_le_iff₀ qpos).mpr
    have h : 1 ≤ A*q*(1+D/gap)/E := (le_div_iff₀ ep).mpr (by simpa using H)
    calc
      _≤A*q*(1+D/gap)/E:=by exact h
      _=_:=by ring
  have L:=Real.log_le_log (one_div_pos.mpr qpos) F
  rw [one_div,Real.log_inv,Real.log_mul (by positivity) (by positivity),
    Real.log_mul ap.ne' (by positivity)] at L
  have lu:=Real.log_le_log qpos q2
  have le0:0≤Real.log (1/E):=Real.log_nonneg ((le_div_iff₀ ep).mpr (by simpa using e1))
  have ld0:0≤Real.log (1+D/gap):=Real.log_nonneg (le_add_of_nonneg_right (div_nonneg dp.le gp.le))
  have la0:0≤Real.log A:=Real.log_nonneg A1
  have l20:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  unfold shortLog
  change |Real.log q|≤_
  change _≤Real.log 2+Real.log A+Real.log (1/E)+Real.log (1+D/gap)
  apply abs_le.mpr
  constructor <;>linarith


#print axioms level_vector_log_cost
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
