import AdS4CFT3.TwistedGeneralLevelPhaseTransport
import AdS4CFT3.TwistedHandleHarmonicTail
/-! Uniform harmonic tail for the actual general-level normalized
microscopic log sums. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Filter
open scoped Topology
def levelActualCutLog {N:ℕ}(K:ℕ)(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ):ℝ:=
  (∑i,∑j,if δ≤a*|rpart w i-rpart w j| then
    shortLog (θ i j) (a*|rpart w i-rpart w j|) else 0)/levelScaleV K N
def levelActualCutHarmonic {N:ℕ}(K:ℕ)(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ)(m:ℕ):ℝ:=
  (∑i,∑j,if δ≤a*|rpart w i-rpart w j| then
    harmonicCut (θ i j) (a*|rpart w i-rpart w j|) m else 0)/levelScaleV K N

theorem level_actual_cut_approx {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(hn:0<N)
    (θ:Fin N→Fin N→ℝ){a δ:ℝ}(ha:0<a)(hd:0<δ)(m:ℕ):
    |levelActualCutLog K w θ a δ-levelActualCutHarmonic K w θ a δ m|≤tailFactor δ m*levelCloudBound K a := by
  let d:=fun i j:Fin N=>a*|rpart w i-rpart w j|
  let f:=fun i j=>if δ≤d i j then shortLog (θ i j) (d i j) else 0
  let g:=fun i j=>if δ≤d i j then harmonicCut (θ i j) (d i j) m else 0
  have hpos:0<levelScaleV K N:=by
    have kr:0<(K:ℝ):=by exact_mod_cast kp
    unfold levelScaleV levelWidth
    positivity
  have H(i j:Fin N):|f i j-g i j|≤tailFactor δ m*Real.exp (-d i j):=by
    unfold f g
    split_ifs with h
    · exact harmonic_tail hd h (θ i j) m
    · simp;exact mul_nonneg (tailFactor_nonneg hd m) (Real.exp_pos _).le
  have hsum:|∑i:Fin N,∑j:Fin N,(f i j-g i j)|≤
    tailFactor δ m*(∑i:Fin N,∑j:Fin N,Real.exp (-d i j)):=by
    calc
      _≤∑i:Fin N,∑j:Fin N,|f i j-g i j|:=by
        rw [←Real.norm_eq_abs]
        apply (norm_sum_le _ _).trans
        apply sum_le_sum;intro i _
        simpa only [Real.norm_eq_abs] using norm_sum_le univ (fun j=>f i j-g i j)
      _≤∑i:Fin N,∑j:Fin N,tailFactor δ m*Real.exp (-d i j):=
        sum_le_sum (fun i _=>sum_le_sum (fun j _=>H i j))
      _=_:=by simp only [mul_sum]
  unfold levelActualCutLog levelActualCutHarmonic
  change |(∑i,∑j,f i j)/levelScaleV K N-(∑i,∑j,g i j)/levelScaleV K N|≤_
  rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos hpos]
  simp_rw [←sum_sub_distrib]
  have ht := div_le_div_of_nonneg_right hsum hpos.le
  rw [mul_div_assoc] at ht
  apply ht.trans
  exact mul_le_mul_of_nonneg_left (by simpa [levelScaleV,d,neg_mul] using level_actual_exp_bound kp S hn ha) (tailFactor_nonneg hd m)


/-- Uniform harmonic tails promote any sequence of proved fixed-band
finite-mode limits to the exact cutoff logarithm. -/
theorem level_cutoff_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))
    (θ:∀N,Fin N→Fin N→ℝ){a δ:ℝ}(ha:0<a)(hd:0<δ)
    (L:ℕ→ℝ)(ell:ℝ)
    (hmode:∀m,Tendsto (fun N=>levelActualCutHarmonic K (w N) (θ N) a δ m) atTop (𝓝 (L m)))
    (hL:Tendsto L atTop (𝓝 ell)):
    Tendsto (fun N=>levelActualCutLog K (w N) (θ N) a δ) atTop (𝓝 ell) := by
  have ht:Tendsto (fun m=>tailFactor δ m*levelCloudBound K a) atTop (𝓝 0):=by
    simpa using (tailFactor_vanish hd).mul_const (levelCloudBound K a)
  rw [Metric.tendsto_nhds] at hL ⊢
  intro ε ep
  have htail:∀ᶠ m in atTop,tailFactor δ m*levelCloudBound K a<ε/3:=
    ht.eventually_lt_const (by positivity)
  have hL' := hL (ε/3) (by positivity)
  obtain ⟨m,hmTail,hmL⟩ := (htail.and hL').exists
  have hM := Metric.tendsto_nhds.mp (hmode m) (ε/3) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),hM] with N hN hM
  have ha0:|levelActualCutLog K (w N) (θ N) a δ-levelActualCutHarmonic K (w N) (θ N) a δ m|<ε/3:=
    (level_actual_cut_approx kp (S N) hN (θ N) ha hd m).trans_lt hmTail
  rw [Real.dist_eq] at *
  calc
    _=|(levelActualCutLog K (w N) (θ N) a δ-levelActualCutHarmonic K (w N) (θ N) a δ m)+
      (levelActualCutHarmonic K (w N) (θ N) a δ m-L m)+(L m-ell)|:=by congr 1;ring
    _≤|levelActualCutLog K (w N) (θ N) a δ-levelActualCutHarmonic K (w N) (θ N) a δ m|+
      |levelActualCutHarmonic K (w N) (θ N) a δ m-L m|+|L m-ell|:=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _<ε:=by linarith


def levelCutMode {N:ℕ}(K:ℕ)(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ)(n:ℕ):ℝ :=
  (∑i,∑j,if δ≤a*|rpart w i-rpart w j| then
    harmonicTerm (θ i j) (a*|rpart w i-rpart w j|) n else 0)/levelScaleV K N

theorem level_cut_harmonic_modes {N:ℕ}(K:ℕ)(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ)(m:ℕ):
    levelActualCutHarmonic K w θ a δ m= -(∑n∈range (m+1),levelCutMode K w θ a δ n) := by
  unfold levelActualCutHarmonic harmonicCut levelCutMode
  simp_rw [show ∀ (p:Prop) [Decidable p] (f:ℕ→ℝ),
      (if p then -(∑n∈range (m+1),f n) else 0)=
      -(∑n∈range (m+1),if p then f n else 0) by intros;split_ifs <;>simp, sum_neg_distrib,neg_div]
  let F := fun (i j:Fin N)(n:ℕ)=>if δ≤a*|rpart w i-rpart w j| then
      harmonicTerm (θ i j) (a*|rpart w i-rpart w j|) n else 0
  have hs:(∑i:Fin N,∑j:Fin N,∑n∈range (m+1),F i j n)=
    ∑n∈range (m+1),∑i:Fin N,∑j:Fin N,F i j n:=by
    calc
      _=∑i:Fin N,∑n∈range (m+1),∑j:Fin N,F i j n:=sum_congr rfl (fun i _=>sum_comm)
      _=_:=sum_comm
  change -((∑i,∑j,∑n∈range (m+1),F i j n)/levelScaleV K N)=
    -(∑n∈range (m+1),(∑i,∑j,F i j n)/levelScaleV K N)
  rw [hs,sum_div]

/-- The actual cutoff log is the negative sum of its supplied single-mode
limits; the uniform tail checks the exchange of the infinite series. -/
theorem level_cutoff_limit_from_modes (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))
    (θ:∀N,Fin N→Fin N→ℝ){a δ:ℝ}(ha:0<a)(hd:0<δ)
    (L:ℕ→ℝ)(hLs:Summable L)
    (hmode:∀n,Tendsto (fun N=>levelCutMode K (w N) (θ N) a δ n) atTop (𝓝 (L n))):
    Tendsto (fun N=>levelActualCutLog K (w N) (θ N) a δ) atTop (𝓝 (-(∑'n,L n))) := by
  apply level_cutoff_limit K kp w S θ ha hd (fun m=>-(∑n∈range (m+1),L n))
  · intro m
    simpa only [level_cut_harmonic_modes] using
      (tendsto_finsetSum (range (m+1)) (fun n _=>hmode n)).neg
  · have hs:=hLs.hasSum.tendsto_sum_nat
    have hm:Tendsto (fun n:ℕ=>n+1) atTop atTop:=tendsto_add_atTop_nat 1
    exact (hs.comp hm).neg


#print axioms level_cutoff_limit_from_modes
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
