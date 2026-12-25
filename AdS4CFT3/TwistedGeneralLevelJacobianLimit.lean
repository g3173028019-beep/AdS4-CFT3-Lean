import AdS4CFT3.TwistedGeneralLevelJacobianL2
import AdS4CFT3.TwistedJacobianLimit
/-! Actual fixed-level Jacobian logarithm is o(N√N), including arbitrary
small individual angular wall clearances. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Real Finset Filter
open scoped Topology Matrix
theorem level_real_det_log_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w):
    |Real.log ‖(jMatrix K (G (hol w))).det‖|≤
      Real.log ((2*N:ℕ).factorial:ℝ)+∑u:Cartan N,Real.log (levelRowEnvelope K w u) := by
  let J:=jMatrix K (G (hol w))
  have hp:0<‖J.det‖:=norm_pos_iff.mpr (det_ne_zero_dissipative (k:=(K:ℝ)) (by exact_mod_cast kp.ne')
    (fun i j=>level_actual_scatter_dissipation S i j))
  have h₁:=level_determinant_physical_lower kp S
  have h₂:=level_determinant_physical_upper kp S
  have h1:(∏u:Cartan N,1/levelRowEnvelope K w u)≤‖J.det‖:=by
    apply (Finset.prod_le_prod₀ (fun u _=>(one_div_pos.mpr (level_rowEnvelope_pos kp S u)).le) (fun u _=>?_)).trans h₁
    apply one_div_le_one_div_of_le (by unfold rowCost;positivity [level_rowMargin_pos S u])
    unfold levelRowEnvelope;linarith [Nat.cast_nonneg (α:=ℝ) K]
  change ‖J.det‖≤_ at h₂
  have p₁:0<(∏u:Cartan N,1/levelRowEnvelope K w u):=prod_pos (fun u _=>one_div_pos.mpr (level_rowEnvelope_pos kp S u))
  have p₂:0<(∏u:Cartan N,levelRowEnvelope K w u):=prod_pos (fun u _=>level_rowEnvelope_pos kp S u)
  have l₁:=Real.log_le_log p₁ h1
  have l₂:=Real.log_le_log hp h₂
  rw [Real.log_prod (fun u _=> (one_div_pos.mpr (level_rowEnvelope_pos kp S u)).ne')] at l₁
  simp only [one_div,Real.log_inv,sum_neg_distrib] at l₁
  have fp:0<((2*N:ℕ).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  rw [Real.log_mul fp.ne' p₂.ne',Real.log_prod (fun u _=>(level_rowEnvelope_pos kp S u).ne')] at l₂
  have fn:0≤Real.log ((2*N:ℕ).factorial:ℝ):=Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos (2*N))))
  apply abs_le.mpr
  exact ⟨by linarith,l₂⟩

theorem level_log_row_cost {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(u:Cartan N):
    Real.log (levelRowEnvelope K w u)≤Real.log ((K:ℝ)+2+8*Real.pi)+4*Real.log ((N:ℝ)+1)+
      max 0 (Real.log (1/rowMargin w u)) := by
  let e:=rowMargin w u
  let X:ℝ:=(N:ℝ)+1
  let C:ℝ:=(K:ℝ)+2+8*Real.pi
  let R:=max 1 (1/e)
  have ep:0<e:=level_rowMargin_pos S u
  have x1:1≤X:=by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have xp:0<X:=zero_lt_one.trans_le x1
  have cp:0<C:=by dsimp [C];positivity
  have r1:1≤R:=le_max_left ..
  have rp:0<R:=zero_lt_one.trans_le r1
  have hn: (N:ℝ)^4≤X^4:=pow_le_pow_left₀ (by positivity) (by dsimp [X];linarith) _
  have h1:(K:ℝ)+2≤((K:ℝ)+2)*X^4*R:=by
    have := mul_le_mul (one_le_pow₀ x1 (n:=4)) r1 (by norm_num : (0:ℝ)≤1) (by positivity:0≤X^4)
    nlinarith [mul_le_mul_of_nonneg_left this (show 0≤(K:ℝ)+2 by positivity)]
  have h2:8*Real.pi*(N:ℝ)^4/e≤8*Real.pi*X^4*R:=by
    rw [div_eq_mul_inv]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hn (by positivity)
    · change e⁻¹ ≤ max 1 (1/e)
      simpa only [one_div] using (le_max_right (1:ℝ) (1/e))
    · exact inv_nonneg.mpr ep.le
    · positivity
  have hen:levelRowEnvelope K w u≤ C*X^4*R:=by
    unfold levelRowEnvelope rowCost
    change (K:ℝ)+2+8*Real.pi*(N:ℝ)^4/e≤_
    dsimp [C]; nlinarith only [h1,h2]
  have hlog:Real.log R=max 0 (Real.log (1/e)) := by
    by_cases h:1/e≤1
    · dsimp [R];rw [max_eq_left h,Real.log_one,max_eq_left (Real.log_nonpos (by positivity) h)]
    · dsimp [R];rw [max_eq_right (le_of_not_ge h),max_eq_right (Real.log_nonneg (le_of_not_ge h))]
  calc
    _≤Real.log (C*X^4*R):=Real.log_le_log (level_rowEnvelope_pos kp S u) hen
    _=_:=by rw [Real.log_mul (by positivity) rp.ne',Real.log_mul cp.ne' (by positivity),
      Real.log_pow,hlog]; rfl

theorem level_actual_log_det_cost {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(hN:0<N):
    |Real.log ‖(jMatrix K (G (hol w))).det‖|≤
      2*(N:ℝ)*(Real.log (2*((K:ℝ)+2+8*Real.pi))+5*Real.log ((N:ℝ)+1))+2*wallEntropy w := by
  have h:=level_real_det_log_bound kp S
  have hs:=sum_le_sum (s:=univ) (fun u _=>level_log_row_cost kp S u)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul] at hs
  have hm:(∑u:Cartan N,max 0 (Real.log (1/rowMargin w u)))=2*wallEntropy w:=by
    rw [Fintype.sum_sum_type];unfold rowMargin wallEntropy; simp;ring
  rw [hm] at hs
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hp:0<((2*N:ℕ).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  have hf:((2*N:ℕ).factorial:ℝ)≤(2*(N:ℝ))^(2*N):=by
    exact_mod_cast Nat.factorial_le_pow (2*N)
  have hl:Real.log ((2*N:ℕ).factorial:ℝ)≤2*(N:ℝ)*(Real.log 2+Real.log ((N:ℝ)+1)):=by
    calc
      _≤Real.log ((2*(N:ℝ))^(2*N)):=Real.log_le_log hp hf
      _=2*(N:ℝ)*Real.log (2*(N:ℝ)):=by rw [Real.log_pow];push_cast;rfl
      _≤2*(N:ℝ)*Real.log (2*((N:ℝ)+1)):=mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)
      _=_:=by rw [Real.log_mul (by norm_num) (by positivity)]
  rw [Real.log_mul (by norm_num: (2:ℝ)≠0) (by positivity: ((K:ℝ)+2+8*Real.pi:ℝ)≠0)]
  push_cast at hs
  linarith

theorem level_actual_determinant_negligible (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):
    Tendsto (fun N:ℕ=>Real.log ‖(jMatrix K (G (hol (w N)))).det‖/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0) := by
  have hs:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hwall: Tendsto (fun N=>2*(wallEntropy (w N)/((N:ℝ)*Real.sqrt N))) atTop (𝓝 (2*0)) :=
    (level_actual_wall_entropy K kp w S).const_mul 2
  have hpoly:=(((tendsto_const_nhds (x:=Real.log (2*((K:ℝ)+2+8*Real.pi)))).div_atTop hs).add
    (log_rank_over_sqrt.const_mul 5)).const_mul 2
  have H:=hpoly.add hwall
  simp only [mul_zero,add_zero] at H
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hr:0<Real.sqrt N:=Real.sqrt_pos.2 hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hn hr)]
  calc
    _≤(2*(N:ℝ)*(Real.log (2*((K:ℝ)+2+8*Real.pi))+5*Real.log ((N:ℝ)+1))+2*wallEntropy (w N))/
        ((N:ℝ)*Real.sqrt N):=div_le_div_of_nonneg_right (level_actual_log_det_cost kp (S N) hN) (by positivity)
    _=_:=by simp only [Function.comp_apply];field_simp [hn.ne',hr.ne']


#print axioms level_actual_determinant_negligible
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
