import AdS4CFT3.TwistedGeneralLevelMarkedCost
import AdS4CFT3.TwistedVacuumMarkedLaw
/-! Uniform absolute continuity of the actual general-level marked pair
intensity at any fixed microscopic radius. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Finset Real
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
theorem levelMarkProbe_nonneg {N:ℕ}(C:ℕ)(U:Finset (Fin N))(w:Point N){R:ℝ}(rp:0≤R):0≤levelMarkProbe C U w R:=by
  apply div_nonneg _ (by unfold levelWidth;positivity);apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;unfold markTerm;split <;>simp [probe_nonneg rp (abs_nonneg _)]
theorem level_true_mark_budget (C:ℕ)(cp:0<C){M:ℕ}(mp:0<M){R ε:ℝ}(rp:0<R)(ep:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State (levelTime C cp) w→∀U:Finset (Fin N),
    probeStiff R (Real.pi/4)/2*levelMarkProbe C U w R≤binWidth M*(Real.pi/4)+ε+markCost M*markMass U:=by
  let δ:=binWidth M
  have hp:0<ε/4:=by positivity
  have kt:Tendsto (fun T:ℝ=>(M:ℝ)*(tailErr T/(2*δ))) atTop (𝓝 0):=by simpa using (tailErr_limit.div_const (2*δ)).const_mul (M:ℝ)
  obtain ⟨T,tp,tb⟩:=((eventually_gt_atTop (0:ℝ)).and (kt.eventually_lt_const hp)).exists
  have hn:Tendsto (fun N:ℕ=>(T/levelWidth C N)*chartCost M) atTop (𝓝 0):=by
    have l:=(((tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul (T*sqrt (C:ℝ))).mul_const (chartCost M))
    simp only [mul_zero,zero_mul] at l
    apply l.congr;intro N;unfold levelWidth scaleN;rw [div_div_eq_mul_div,div_eq_mul_inv]
  filter_upwards [eventually_gt_atTop (0:ℕ),hn.eventually_lt_const hp,level_normalized_upper_eventually C cp hp] with N np small upper
  intro w S U
  have e:=level_normalized_marked_control cp S np mp U tp rp
  have d:=level_finite_bins w np mp cp tp
  change (T/levelWidth C N)*chartCost M<ε/4 at small;change (M:ℝ)*(tailErr T/(2*δ))<ε/4 at tb
  change levelBinCS C w (levelSampleTag C mp w) binBase+levelBinInteraction C (levelSampleTag C mp w) binBase δ T+_≤_ at e
  change _≤levelBinCS C w (levelSampleTag C mp w) binBase+levelBinInteraction C (levelSampleTag C mp w) binBase δ T+δ*(Real.pi/4)+_+_ at d
  change _≤δ*(Real.pi/4)+ε+_
  linarith only [small,tb,upper w S,e,d,levelSampledLoss_nonneg C mp w,ep]
theorem level_global_mark_absolute_continuity (C:ℕ)(cp:0<C){R ε:ℝ}(rp:0<R)(ep:0<ε):
    ∃ξ:ℝ,0<ξ ∧ ∀ᶠ N:ℕ in atTop,∀w:Point N,State (levelTime C cp) w→∀U:Finset (Fin N),markMass U≤ξ→levelMarkProbe C U w R<ε:=by
  let K:=probeStiff R (Real.pi/4)
  have kp:0<K:=probeStiff_pos (by positivity) (by linarith [Real.pi_pos])
  let e:=K*ε/8;have ee:0<e:=by dsimp [e];positivity
  obtain ⟨M,mp,h⟩:=width_small ee
  let cost:=markCost M;let ξ:=e/(|cost|+1)
  have ξp:0<ξ:=by dsimp [ξ];positivity
  have ce:(|cost|+1)*ξ=e:=by dsimp [ξ];field_simp [show |cost|+1≠0 by positivity]
  refine ⟨ξ,ξp,?_⟩
  filter_upwards [level_true_mark_budget C cp mp rp ee] with N bd
  intro w S U hU
  have a:=bd w S U
  have m0:0≤markMass U:=by unfold markMass;positivity
  have cm:cost*markMass U≤e:=calc
    _≤(|cost|+1)*markMass U:=mul_le_mul_of_nonneg_right (by linarith [le_abs_self cost]) m0
    _≤(|cost|+1)*ξ:=mul_le_mul_of_nonneg_left hU (by positivity)
    _=e:=ce
  change K/2*levelMarkProbe C U w R≤_+e+cost*markMass U at a
  apply (mul_lt_mul_iff_right₀ (show 0<K/2 by positivity)).mp
  dsimp only [e] at a cm h;linarith only [a,cm,h,mul_pos kp ep]
theorem level_sparse_probe_limit (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N))(U:(N:ℕ)→Finset (Fin N))
    (van:Tendsto (fun N=>markMass (U N)) atTop (𝓝 0)){R:ℝ}(rp:0<R):
    Tendsto (fun N=>levelMarkProbe C (U N) (w N) R) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep;obtain ⟨ξ,xp,a⟩:=level_global_mark_absolute_continuity C cp rp ep
  filter_upwards [a,van.eventually_lt_const xp] with N b c
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (levelMarkProbe_nonneg C _ _ rp.le)];exact b _ (S N) (U N) c.le
def levelMarkNeighbors {N:ℕ}(C:ℕ)(U:Finset (Fin N))(w:Point N)(R:ℝ):ℝ:=(∑i,∑j,if i∈U ∧ |rpart w i-rpart w j|≤R then (1:ℝ) else 0)/((N:ℝ)*(C:ℝ)*levelWidth C N)
theorem level_mark_count_le {N:ℕ}(C:ℕ)(U:Finset (Fin N))(w:Point N){R:ℝ}(rr:0≤R):0≤levelMarkNeighbors C U w R ∧ levelMarkNeighbors C U w R≤2*levelMarkProbe C U w (R+1):=by
  have H(i j:Fin N):(if i∈U ∧ |rpart w i-rpart w j|≤R then (1:ℝ) else 0)≤2*markTerm U (rpart w) (R+1) i j:=by
    by_cases h:i∈U
    · simp only [h,true_and,markTerm,ite_true]
      split_ifs with d
      · rw [probe_eval (by linarith:0≤R+1) (abs_nonneg _),max_eq_left (by linarith:0≤R+1-|rpart w i-rpart w j|)]
        nlinarith only [mul_nonneg (show 0≤R-|rpart w i-rpart w j| by linarith) (show 0≤2+R-|rpart w i-rpart w j| by linarith)]
      · exact mul_nonneg (by norm_num) (probe_nonneg (by linarith) (abs_nonneg _))
    · simp [h,markTerm]
  constructor
  · apply div_nonneg _ (by unfold levelWidth;positivity);apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;split <;>norm_num
  have d:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>H i j))
  simp only [←mul_sum] at d
  unfold levelMarkNeighbors levelMarkProbe;rw [←mul_div_assoc];exact div_le_div_of_nonneg_right d (by unfold levelWidth;positivity)
theorem level_sparse_neighbor_limit (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N))(U:(N:ℕ)→Finset (Fin N))
    (van:Tendsto (fun N=>markMass (U N)) atTop (𝓝 0)){R:ℝ}(rp:0≤R):
    Tendsto (fun N=>levelMarkNeighbors C (U N) (w N) R) atTop (𝓝 0):=by
  apply squeeze_zero (fun N=>(level_mark_count_le C _ _ rp).1) (fun N=>(level_mark_count_le C _ _ rp).2) _
  simpa using (level_sparse_probe_limit C cp w S U van (R:=R+1) (by linarith)).const_mul 2
def levelPhaseMarks {N:ℕ}(C:ℕ)(w:Point N)(e:ℝ):Finset (Fin N):=univ.filter (fun i=>e≤|b (levelRadialX C w i)-apart w i|)
theorem level_phase_marks_vanish (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N)){e:ℝ}(ep:0<e):
    Tendsto (fun N=>markMass (levelPhaseMarks C (w N) e)) atTop (𝓝 0):=by
  have eq(N:ℕ):markMass (levelPhaseMarks C (w N) e)≤levelFullAngle C (w N)/e^2:=by
    let U:=levelPhaseMarks C (w N) e
    have one(i:Fin N)(hi:i∈U):e^2≤(b (levelRadialX C (w N) i)-apart (w N) i)^2:=by have h:e≤|b (levelRadialX C (w N) i)-apart (w N) i|:=(mem_filter.mp hi).2;simpa using (sq_le_sq₀ ep.le (abs_nonneg _)).mpr h
    have c:=sum_le_sum (s:=U) (fun i hi=>one i hi)
    have d:=sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _=>sq_nonneg (b (levelRadialX C (w N) i)-apart (w N) i))
    simp only [sum_const,nsmul_eq_mul] at c
    change (U.card:ℝ)/(N:ℝ)≤_ /e^2;apply (le_div_iff₀ (sq_pos_of_pos ep)).mpr
    unfold levelFullAngle;rw [div_mul_eq_mul_div];exact div_le_div_of_nonneg_right (c.trans d) (Nat.cast_nonneg ..)
  apply squeeze_zero (fun N=>by unfold markMass;positivity) eq _
  simpa using (level_angular_profile C cp w S).div_const (e^2)
theorem level_actual_pair_phase_outliers (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N)){e R:ℝ}(ep:0<e)(rp:0≤R):
    Tendsto (fun N=>levelMarkNeighbors C (levelPhaseMarks C (w N) e) (w N) R) atTop (𝓝 0):=level_sparse_neighbor_limit C cp w S _ (level_phase_marks_vanish C cp w S ep) rp

#print axioms level_global_mark_absolute_continuity
#print axioms level_actual_pair_phase_outliers
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
