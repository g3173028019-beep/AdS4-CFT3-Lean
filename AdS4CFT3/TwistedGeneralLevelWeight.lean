import AdS4CFT3.TwistedGeneralLevelJacobianLimit
import AdS4CFT3.TwistedActualWeightKernels
/-! Full weight factor identity at all positive levels. The unshifted
state is legitimate since the uniform phase shift preserves the handle. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Real Finset Set Filter RadialBethe
open scoped Topology ComplexConjugate
theorem level_actualT_neg {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w){i j:Fin N}(h:i<j):
    actualT w i j<0:=sub_neg.mpr (level_strict_radial_order kp S h)

theorem level_actualA_inside {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i j:Fin N):
    actualA w i j∈Ioo 0 (2*Real.pi):=by
  have a:=angles S i;have b:=angles S j
  unfold actualA;exact ⟨by linarith [a.2,b.2],by linarith [a.1,b.1]⟩

theorem level_actual_radii {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i:Fin N):
    ‖hol w (low i)‖=‖hol w (high i)‖:=by
  change ‖Complex.exp (w (low i))‖=‖Complex.exp (w (high i))‖
  rw [Complex.norm_exp,Complex.norm_exp,high_im S i]
  simp [bar,period,Complex.mul_re]

theorem level_actual_matter_norm {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i j:Fin N):
    ‖actualMatter w i j‖=‖node (actualA w i j) (2*actualT w i j)‖:=by
  let x:=hol w (low i);let y:=hol w (high i);let z:=hol w (high j)
  have hx:x≠0:=Complex.exp_ne_zero _;have hy:y≠0:=Complex.exp_ne_zero _
  have fact:(z-I*x)*(x-I*z)/(x*y)= -I*(x/y)*(1-(I*(z/x))^2):=by
    rw [show (z-I*x)*(x-I*z)= -I*(x^2+z^2) by linear_combination (x*z)*Complex.I_sq,mul_pow,Complex.I_sq,neg_one_mul]
    field_simp [hx,hy] <;>ring
  have F:=level_actual_scatter_polar S i j
  change I*(z/x)=(Real.exp (actualT w i j):ℂ)*phase (Real.pi/2-(apart w i+apart w j)) at F
  change ‖(z-I*x)*(x-I*z)/(x*y)‖=_
  rw [fact,F,←node_double,norm_mul,norm_mul,norm_neg,Complex.norm_I,norm_div,
    show ‖x‖=‖y‖ from level_actual_radii kp S i,div_self (norm_ne_zero_iff.mpr hy),one_mul,one_mul]
  congr 2
  unfold actualA;ring

theorem level_actual_high_ratio {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i j:Fin N):
    hol w (high j)/hol w (high i)=(Real.exp (actualT w i j):ℂ)*phase (-actualD w i j):=by
  unfold hol;rw [←Complex.exp_sub,unit_cis,Complex.ofReal_exp,←Complex.exp_add,high_im S j,high_im S i];congr 1
  apply Complex.ext <;>simp [actualT,actualD,rpart,apart,bar,period,Complex.mul_re,Complex.mul_im] <;>ring

theorem level_actual_vector_norm {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w){i j:Fin N}(h:i≠j):
    ‖vectorAt (hol w) i j‖=‖node (actualD w i j) (actualT w i j)‖^2:=by
  rw [vectorAt,if_neg h,actual_low_ratio,level_actual_high_ratio kp S]
  change ‖node (actualD w i j) (actualT w i j)*node (-actualD w i j) (actualT w i j)‖=_
  rw [norm_mul,node_neg_norm,pow_two]

theorem level_actual_factors_nz {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i j:Fin N):
    actualMatter w i j≠0 ∧ vectorAt (hol w) i j≠0 := by
  constructor
  · apply norm_ne_zero_iff.mp;rw [level_actual_matter_norm kp S]
    exact norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (nSlit_public (level_actualA_inside kp S i j) _))
  · by_cases h:i=j
    · simp [vectorAt,h]
    · apply norm_ne_zero_iff.mp
      rw [level_actual_vector_norm kp S h]
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      apply node_nonzero_radial
      intro hT
      have e:rpart w j=rpart w i:=sub_eq_zero.mp hT
      exact h ((level_strict_radial_order kp S).injective e).symm

theorem level_actual_log_pair {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w){i j:Fin N}(h:i<j):
    actualLog w i j+actualLog w j i=
      2*shortLog (actualA w i j) (-2*actualT w i j)-
      4*shortLog (actualD w i j) (-actualT w i j) := by
  have T:actualT w j i=-actualT w i j:=by unfold actualT;ring
  have D:actualD w j i=-actualD w i j:=by unfold actualD;ring
  have A:actualA w j i=actualA w i j:=by unfold actualA;ring
  have vm:=real_log_reflection (θ:=actualD w i j) (t:= -actualT w i j)
    (by rw [neg_neg];exact node_nonzero_radial _ (level_actualT_neg kp S h).ne)
  have mm:=real_log_reflection (θ:=actualA w i j) (t:= -(2*actualT w i j))
    (by rw [neg_neg];exact Complex.slitPlane_ne_zero (nSlit_public (level_actualA_inside kp S i j) _))
  simp only [neg_neg] at vm mm
  unfold actualLog shortLog
  rw [level_actual_matter_norm kp S i j,level_actual_matter_norm kp S j i,level_actual_vector_norm kp S h.ne,
    level_actual_vector_norm kp S h.ne',T,D,A,node_neg_norm]
  rw [show 2*-actualT w i j= -(2*actualT w i j) by ring,Real.log_pow,Real.log_pow]
  unfold realLog at vm mm
  rw [show -(-2*actualT w i j)=2*actualT w i j by ring,neg_neg]
  push_cast at *
  linarith


theorem level_actual_log_pair_abs {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w){i j:Fin N}(h:i<j):
    actualLog w i j+actualLog w j i=
      2*shortLog (Real.pi+2*(apart w i+apart w j)) (2*|rpart w i-rpart w j|)-
      4*shortLog (apart w j-apart w i) |rpart w i-rpart w j| := by
  rw [level_actual_log_pair kp S h]
  have hn:0≤rpart w i-rpart w j:=sub_nonneg.mpr (level_strict_radial_order kp S h).le
  rw [abs_of_nonneg hn]
  unfold actualA actualD actualT
  rw [shortLog_reflection]
  rw [show -2*(rpart w j-rpart w i)=2*(rpart w i-rpart w j) by ring]
  rw [neg_sub]

theorem level_diagonal_actual {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i:Fin N):
    actualLog w i i=Real.log (2*Real.cos (2*apart w i)):=by
  have h:=angles S i
  have hp:0<Real.cos (2*apart w i):=Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1],by linarith [h.2]⟩
  have eq:‖node (Real.pi-2*(apart w i+apart w i)) 0‖=2*Real.cos (2*apart w i) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hp.le),
      ←Complex.normSq_eq_norm_sq,Complex.normSq_apply,node_re,node_im,Real.exp_zero,
      Real.cos_pi_sub,Real.sin_pi_sub]
    have H:Real.cos (2*(apart w i+apart w i))=2*(Real.cos (2*apart w i))^2-1:=by
      rw [show 2*(apart w i+apart w i)=2*(2*apart w i) by ring,Real.cos_two_mul]
    rw [H]
    have S1:=Real.sin_sq_add_cos_sq (2*(apart w i+apart w i))
    rw [H] at S1
    nlinarith
  unfold actualLog
  rw [level_actual_matter_norm kp S]
  simp [actualT,actualA,vectorAt,eq]

theorem level_actual_weight_product {N:ℕ}(K:ℕ)(w:Point N):
    handleAt K (hol w)=(-1:ℂ)^(N^2)*((ordinaryAt K (hol w)).det*
      (∏i:Fin N,∏j:Fin N,actualMatter w i j/vectorAt (hol w) i j))^2:=by
  unfold handleAt actualMatter cartanAt
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [div_mul_eq_div_div]

theorem level_actual_weight_log {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w):
    Real.log ‖handleAt K (hol w)‖=
      2*(Real.log ‖(jMatrix K (G (hol w))).det‖ +
        (∑i:Fin N,Real.log (2*Real.cos (2*apart w i)))+
        ∑i:Fin N,∑j:Fin N,if i < j then
          2*shortLog (Real.pi+2*(apart w i+apart w j)) (2*|rpart w i-rpart w j|)-
          4*shortLog (apart w j-apart w i) |rpart w i-rpart w j| else 0) := by
  have qnz(i j:Fin N):‖actualMatter w i j/vectorAt (hol w) i j‖≠0:=
    norm_ne_zero_iff.mpr (div_ne_zero (level_actual_factors_nz kp S i j).1 (level_actual_factors_nz kp S i j).2)
  have pnz(i:Fin N):(∏j:Fin N,‖actualMatter w i j/vectorAt (hol w) i j‖)≠0:=
    prod_ne_zero_iff.mpr (fun j _=>qnz i j)
  have logs:Real.log ‖∏i:Fin N,∏j:Fin N,actualMatter w i j/vectorAt (hol w) i j‖=
      ∑i:Fin N,∑j:Fin N,actualLog w i j := by
    simp_rw [norm_prod];rw [Real.log_prod (fun i _=>pnz i)]
    apply sum_congr rfl;intro i _
    rw [Real.log_prod (fun j _=>qnz i j)]
    apply sum_congr rfl;intro j _
    rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (level_actual_factors_nz kp S i j).1)
      (norm_ne_zero_iff.mpr (level_actual_factors_nz kp S i j).2)]
    rfl
  have nz:‖∏i:Fin N,∏j:Fin N,actualMatter w i j/vectorAt (hol w) i j‖≠0:=by
    simp_rw [norm_prod];exact prod_ne_zero_iff.mpr (fun i _=>pnz i)
  have m(u:Cartan N):‖multiplicative K (hol w) u‖=1:=by
    rw [←exp_logged K S.1 u,level_logged kp S u,Complex.norm_exp]
    simp [center,period,Complex.add_re,Complex.mul_re,Complex.mul_im]
  have d: ‖(ordinaryAt K (hol w)).det‖=‖(jMatrix K (G (hol w))).det‖:=by
    unfold ordinaryAt;rw [Matrix.det_mul,Matrix.det_diagonal,norm_mul,norm_prod]
    simp [m]
  have dn:‖(ordinaryAt K (hol w)).det‖≠0:=by
    rw [d];exact norm_ne_zero_iff.mpr (det_ne_zero_dissipative (k:=(K:ℝ)) (by exact_mod_cast kp.ne') (fun i j=>level_actual_scatter_dissipation S i j))
  rw [level_actual_weight_product K,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow,Real.log_pow,norm_mul,
    Real.log_mul dn nz,logs,d,square_split_fin]
  simp_rw [level_diagonal_actual kp S]
  have H:(∑i:Fin N,∑j:Fin N,if i < j then actualLog w i j+actualLog w j i else 0)=
      ∑i:Fin N,∑j:Fin N,if i < j then
          2*shortLog (Real.pi+2*(apart w i+apart w j)) (2*|rpart w i-rpart w j|)-
          4*shortLog (apart w j-apart w i) |rpart w i-rpart w j| else 0 := by
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    split_ifs with hh
    · exact level_actual_log_pair_abs kp S hh
    · rfl
  rw [H]
  push_cast
  ring


theorem level_diagonal_cost {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i:Fin N):
    |Real.log (2*Real.cos (2*apart w i))|≤Real.log 2+
      max 0 (Real.log (1/wallMargin w i)) := by
  let e:=wallMargin w i
  have ep:0<e:=level_wallMargin_pos S i
  have eupper:e≤Real.pi/4:=by unfold e wallMargin;linarith [abs_nonneg (apart w i)]
  have he:2*Real.cos (2*apart w i)=2*Real.sin (2*e):=by
    have hx:2*e=Real.pi/2-2*|apart w i|:=by unfold e wallMargin;ring
    rw [hx,Real.sin_pi_div_two_sub,←abs_of_nonneg (show (0:ℝ)≤2 by norm_num),←abs_mul,Real.cos_abs]
    norm_num
  have hs:=Real.mul_le_sin (show 0≤2*e by positivity) (show 2*e≤Real.pi/2 by linarith)
  have hc: e≤2*Real.cos (2*apart w i):=by
    rw [he]
    have hπ:Real.pi<8:=by linarith [Real.pi_lt_four]
    have t: e≤2/Real.pi*(2*e)*2:=by
      rw [show 2/Real.pi*(2*e)*2=8*e/Real.pi by ring]
      exact (le_div_iff₀ Real.pi_pos).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hπ.le) ep.le])
    linarith
  have hp:0<2*Real.cos (2*apart w i):=ep.trans_le hc
  have hn:=Real.log_le_log ep hc
  have hu:=Real.log_le_log hp (show 2*Real.cos (2*apart w i)≤2 by linarith [Real.cos_le_one (2*apart w i)])
  have hl: -Real.log e=Real.log (1/e):=by rw [one_div,Real.log_inv]
  apply abs_le.mpr
  constructor
  · linarith [le_max_right (0:ℝ) (Real.log (1/e)),Real.log_nonneg (show (1:ℝ)≤2 by norm_num)]
  · linarith [le_max_left (0:ℝ) (Real.log (1/e))]

theorem level_actual_diagonal_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w):
    |actualDiagonal w|≤(N:ℝ)*Real.log 2+wallEntropy w := by
  unfold actualDiagonal wallEntropy
  rw [←Real.norm_eq_abs]
  apply (norm_sum_le _ _).trans
  have hb:=sum_le_sum (s:=univ) (fun i _=>level_diagonal_cost kp S i)
  simpa [Real.norm_eq_abs,sum_add_distrib] using hb

theorem level_actual_diagonal_negligible (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):
    Filter.Tendsto (fun N=>actualDiagonal (w N)/((N:ℝ)*Real.sqrt N)) Filter.atTop (𝓝 0):=by
  have hs:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have lim:=((tendsto_const_nhds (x:=Real.log 2)).div_atTop hs).add (level_actual_wall_entropy K kp w S)
  simp only [add_zero] at lim
  apply squeeze_zero_norm' _ lim
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with N hN
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hr:0<Real.sqrt N:=Real.sqrt_pos.2 hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hn hr)]
  calc
    _≤((N:ℝ)*Real.log 2+wallEntropy (w N))/((N:ℝ)*Real.sqrt N):=
      div_le_div_of_nonneg_right (level_actual_diagonal_bound kp (S N)) (by positivity)
    _=_:=by simp only [Function.comp_apply];field_simp [hn.ne',hr.ne']


#print axioms level_actual_weight_log
#print axioms level_actual_diagonal_negligible
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
