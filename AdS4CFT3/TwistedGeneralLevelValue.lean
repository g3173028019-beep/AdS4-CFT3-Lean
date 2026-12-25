import AdS4CFT3.TwistedGeneralLevelLower
import AdS4CFT3.TwistedVacuumValueLimit
/-! Actual fixed-level Yang–Yang law. The selected finite solution has
value π²√k/(6√2) at scale N√N. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate

theorem level_value_relation {N K:ℕ}(kp:0<K)(w:Point N):
    levelYang K (rpart w) (apart w)/((N:ℝ)*sqrt N)=sqrt (K:ℝ)*levelValue K w:=by
  have kn:0<(K:ℝ):=by exact_mod_cast kp
  have sk:0<sqrt (K:ℝ):=sqrt_pos.mpr kn
  by_cases nz:N=0
  · subst N;simp [levelValue,levelWidth]
  have np:0<(N:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero nz
  have sn:0<sqrt (N:ℝ):=sqrt_pos.mpr np
  unfold levelValue levelWidth
  field_simp [kn.ne',sk.ne',np.ne',sn.ne']
  rw [Real.sq_sqrt kn.le]

theorem level_normalized_upper_eventually (K:ℕ)(kp:0<K){ε:ℝ}(he:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State (levelTime K kp) w→levelValue K w≤optimalValue+ε:=by
  have sk:0<sqrt (K:ℝ):=sqrt_pos.mpr (by exact_mod_cast kp)
  filter_upwards [level_sharp_upper_eventually K kp (mul_pos sk he)] with N h
  intro w S;have e:=h w S
  rw [level_value_relation kp w,←mul_add] at e
  exact (mul_le_mul_iff_right₀ sk).mp (by simpa [mul_comm] using e)
theorem level_mesh_eventually (K:ℕ)(kp:0<K){M:ℕ}(hM:0<M){ε:ℝ}(ep:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State (levelTime K kp) w→ optimalValue+levelSampledLoss K hM w+levelExteriorLoss K w≤levelValue K w+binWidth M*(Real.pi/4)+ε:=by
  have hp:0<ε/2:=by positivity
  have kt:Tendsto (fun T:ℝ=>(M:ℝ)*(tailErr T/(2*binWidth M))) atTop (𝓝 0):=by
    simpa using (tailErr_limit.div_const (2*binWidth M)).const_mul (M:ℝ)
  obtain ⟨T,tp,tb⟩:=((eventually_gt_atTop (0:ℝ)).and (kt.eventually_lt_const hp)).exists
  have hn:Tendsto (fun N:ℕ=>(T/levelWidth K N)*chartCost M) atTop (𝓝 0):=by
    have l:=(((tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul (T*sqrt (K:ℝ))).mul_const (chartCost M))
    simp only [mul_zero,zero_mul] at l
    apply l.congr
    intro N;unfold levelWidth scaleN
    rw [div_div_eq_mul_div,div_eq_mul_inv]
  filter_upwards [eventually_gt_atTop (0:ℕ),hn.eventually_lt_const hp] with N np sz
  intro w S;have f:=level_sharp_finite_lower kp S np hM tp;change (T/levelWidth K N)*chartCost M<ε/2 at sz
  change (M:ℝ)*(tailErr T/(2*binWidth M))<ε/2 at tb;linarith
theorem level_sharp_lower_eventually (K:ℕ)(kp:0<K){ε:ℝ}(ep:0<ε):∀ᶠ N:ℕ in atTop,∀w:Point N,State (levelTime K kp) w→ optimalValue-ε≤levelValue K w:=by
  have hp:0<ε/2:=by positivity
  obtain ⟨M,mp,mb⟩:=width_small hp
  filter_upwards [level_mesh_eventually K kp mp hp] with N yy
  intro w S;linarith [yy w S,levelSampledLoss_nonneg K mp w,levelExteriorLoss_nonneg K w]
theorem level_value_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):
    Tendsto (fun N=>levelValue K (w N)) atTop (𝓝 optimalValue):=by
  rw [Metric.tendsto_nhds];intro ε ep;have hp:0<ε/2:=by positivity
  filter_upwards [level_sharp_lower_eventually K kp hp,level_normalized_upper_eventually K kp hp] with N lo hi
  rw [Real.dist_eq,abs_lt];constructor <;>linarith [lo (w N) (S N),hi (w N) (S N)]
theorem level_exterior_loss_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):
    Tendsto (fun N=>levelExteriorLoss K (w N)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep;have hp:0<ε/3:=by positivity
  obtain ⟨M,mp,mb⟩:=width_small hp
  filter_upwards [level_mesh_eventually K kp mp hp,level_normalized_upper_eventually K kp hp] with N cmp hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (levelExteriorLoss_nonneg K _)];linarith [cmp (w N) (S N),hi (w N) (S N),levelSampledLoss_nonneg K mp (w N)]

#print axioms level_value_limit
#print axioms level_exterior_loss_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
