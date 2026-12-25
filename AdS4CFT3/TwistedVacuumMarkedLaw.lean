import AdS4CFT3.TwistedVacuumMarkedCost
import AdS4CFT3.TwistedVacuumPhaseLaw
/-! # Global absolute continuity of the genuine microscopic pair intensity
Any o(N) marked particles see only o(N√N) neighbors at any fixed
microscopic radius, without a bulk cutoff. The result is uniform in the
marked set and remains valid for angular outliers, edges, or remote
unscaled particles. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Finset Real
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
theorem true_mark_budget {M:ℕ}(mp:0<M){R ε:ℝ}(rp:0<R)(ep:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State 1 w→∀U:Finset (Fin N),
    probeStiff R (Real.pi/4)/2*markProbe U w R≤binWidth M*(Real.pi/4)+ε+markCost M*markMass U:=by
  let δ:=binWidth M
  have hp:0<ε/4:=by positivity
  have kt:Tendsto (fun T:ℝ=>(M:ℝ)*(tailErr T/(2*δ))) atTop (𝓝 0):=by simpa using (tailErr_limit.div_const (2*δ)).const_mul (M:ℝ)
  obtain ⟨T,tp,tb⟩:=((eventually_gt_atTop (0:ℝ)).and (kt.eventually_lt_const hp)).exists
  have hn:Tendsto (fun N:ℕ=>(T/Real.sqrt N)*chartCost M) atTop (𝓝 0):=by simpa [scaleN,div_eq_mul_inv] using (((tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul T).mul_const (chartCost M))
  filter_upwards [eventually_gt_atTop (0:ℕ),hn.eventually_lt_const hp,sharp_upper_eventually hp] with N np small upper
  intro w S U
  have e:=normalized_marked_control S np mp U tp rp
  have d:=sharp_finite_bins w np mp tp
  change (T/Real.sqrt N)*chartCost M<ε/4 at small;change (M:ℝ)*(tailErr T/(2*δ))<ε/4 at tb
  change binCS w (sampleTag mp w) binBase+binInteraction (sampleTag mp w) binBase δ T+_≤_ at e
  change _≤binCS w (sampleTag mp w) binBase+binInteraction (sampleTag mp w) binBase δ T+δ*(Real.pi/4)+_+_ at d
  change _≤δ*(Real.pi/4)+ε+_
  linarith only [small,tb,upper w S,e,d,sampledLoss_nonneg mp w,ep]
theorem global_mark_absolute_continuity {R ε:ℝ}(rp:0<R)(ep:0<ε):
    ∃ξ:ℝ,0<ξ ∧ ∀ᶠ N:ℕ in atTop,∀w:Point N,State 1 w→∀U:Finset (Fin N),markMass U≤ξ→markProbe U w R<ε:=by
  let K:=probeStiff R (Real.pi/4)
  have kp:0<K:=probeStiff_pos (by positivity) (by linarith [Real.pi_pos])
  let e:=K*ε/8;have ee:0<e:=by dsimp [e];positivity
  obtain ⟨M,mp,h⟩:=width_small ee
  let C:=markCost M;let ξ:=e/(|C|+1)
  have ξp:0<ξ:=by dsimp [ξ];positivity
  have ce:(|C|+1)*ξ=e:=by dsimp [ξ];field_simp [show |C|+1≠0 by positivity]
  refine ⟨ξ,ξp,?_⟩
  filter_upwards [true_mark_budget mp rp ee] with N bd
  intro w S U hU
  have a:=bd w S U
  have m0:0≤markMass U:=by unfold markMass;positivity
  have cm:C*markMass U≤e:=calc
    _≤(|C|+1)*markMass U:=mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) m0
    _≤(|C|+1)*ξ:=mul_le_mul_of_nonneg_left hU (by positivity)
    _=e:=ce
  change K/2*markProbe U w R≤_+e+C*markMass U at a
  apply (mul_lt_mul_iff_right₀ (show 0<K/2 by positivity)).mp
  dsimp only [e] at a cm h;linarith only [a,cm,h,mul_pos kp ep]
theorem sparse_probe_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(U:(N:ℕ)→Finset (Fin N))
    (van:Tendsto (fun N=>markMass (U N)) atTop (𝓝 0)){R:ℝ}(rp:0<R):
    Tendsto (fun N=>markProbe (U N) (w N) R) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep;obtain ⟨ξ,xp,a⟩:=global_mark_absolute_continuity rp ep
  filter_upwards [a,van.eventually_lt_const xp] with N b c
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (markProbe_nonneg _ _ rp.le)];exact b _ (S N) (U N) c.le
def markNeighbors {N:ℕ}(U:Finset (Fin N))(w:Point N)(R:ℝ):ℝ:=(∑i,∑j,if i∈U ∧ |rpart w i-rpart w j|≤R then (1:ℝ) else 0)/((N:ℝ)*Real.sqrt N)
theorem mark_count_le {N:ℕ}(U:Finset (Fin N))(w:Point N){R:ℝ}(rr:0≤R):0≤markNeighbors U w R ∧ markNeighbors U w R≤2*markProbe U w (R+1):=by
  have H(i j:Fin N):(if i∈U ∧ |rpart w i-rpart w j|≤R then (1:ℝ) else 0)≤2*markTerm U (rpart w) (R+1) i j:=by
    by_cases h:i∈U
    · simp only [h,true_and,markTerm,ite_true]
      split_ifs with d
      · rw [probe_eval (by linarith:0≤R+1) (abs_nonneg _),max_eq_left (by linarith:0≤R+1-|rpart w i-rpart w j|)]
        nlinarith only [mul_nonneg (show 0≤R-|rpart w i-rpart w j| by linarith) (show 0≤2+R-|rpart w i-rpart w j| by linarith)]
      · exact mul_nonneg (by norm_num) (probe_nonneg (by linarith) (abs_nonneg _))
    · simp [h,markTerm]
  constructor
  · apply div_nonneg _ (by positivity);apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;split <;>norm_num
  have d:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>H i j))
  simp only [←mul_sum] at d
  unfold markNeighbors markProbe;rw [←mul_div_assoc];exact div_le_div_of_nonneg_right d (by positivity)
theorem sparse_neighbor_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(U:(N:ℕ)→Finset (Fin N))
    (van:Tendsto (fun N=>markMass (U N)) atTop (𝓝 0)){R:ℝ}(rp:0≤R):
    Tendsto (fun N=>markNeighbors (U N) (w N) R) atTop (𝓝 0):=by
  apply squeeze_zero (fun N=>(mark_count_le _ _ rp).1) (fun N=>(mark_count_le _ _ rp).2) _
  simpa using (sparse_probe_limit w S U van (R:=R+1) (by linarith)).const_mul 2
def phaseMarks {N:ℕ}(w:Point N)(e:ℝ):Finset (Fin N):=univ.filter (fun i=>e≤|b (radialX w i)-apart w i|)
theorem phase_marks_vanish (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)){e:ℝ}(ep:0<e):
    Tendsto (fun N=>markMass (phaseMarks (w N) e)) atTop (𝓝 0):=by
  have eq(N:ℕ):markMass (phaseMarks (w N) e)≤fullAngleError (w N)/e^2:=by
    let U:=phaseMarks (w N) e
    have one(i:Fin N)(hi:i∈U):e^2≤(b (radialX (w N) i)-apart (w N) i)^2:=by have h:e≤|b (radialX (w N) i)-apart (w N) i|:=(mem_filter.mp hi).2;simpa using (sq_le_sq₀ ep.le (abs_nonneg _)).mpr h
    have c:=sum_le_sum (s:=U) (fun i hi=>one i hi)
    have d:=sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _=>sq_nonneg (b (radialX (w N) i)-apart (w N) i))
    simp only [sum_const,nsmul_eq_mul] at c
    change (U.card:ℝ)/(N:ℝ)≤_ /e^2;apply (le_div_iff₀ (sq_pos_of_pos ep)).mpr
    unfold fullAngleError;rw [div_mul_eq_mul_div];exact div_le_div_of_nonneg_right (c.trans d) (Nat.cast_nonneg ..)
  apply squeeze_zero (fun N=>by unfold markMass;positivity) eq _
  simpa using (actual_angular_profile w S).div_const (e^2)
theorem actual_pair_phase_outliers (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)){e R:ℝ}(ep:0<e)(rp:0≤R):
    Tendsto (fun N=>markNeighbors (phaseMarks (w N) e) (w N) R) atTop (𝓝 0):=sparse_neighbor_limit w S _ (phase_marks_vanish w S ep) rp
#print axioms global_mark_absolute_continuity
#print axioms actual_pair_phase_outliers
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

