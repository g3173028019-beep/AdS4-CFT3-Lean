import AdS4CFT3.TwistedVacuumExpCloud
import AdS4CFT3.TwistedVectorSparseLimit

/-! Uniform large-rank control of harmonic truncation away from coincident
radial pairs. The error keeps its exponential radial envelope, so summing
over all actual pairs does not introduce an extra N² growth. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Filter RadialBethe
open scoped Topology

def harmonicTerm (θ s:ℝ)(n:ℕ):ℝ:=Real.cos (n*θ)/(n:ℝ)*Real.exp (n*(-s))
def harmonicCut (θ s:ℝ)(m:ℕ):ℝ:= -(∑n∈range (m+1),harmonicTerm θ s n)
def tailFactor (δ:ℝ)(m:ℕ):ℝ:=(Real.exp (-δ))^m/(1-Real.exp (-δ))

theorem harmonic_term_tail {δ s:ℝ}(hd:0<δ)(hs:δ≤s)(θ:ℝ)(m n:ℕ):
    ‖harmonicTerm θ s (n+(m+1))‖≤Real.exp (-s)*Real.exp (-δ)^m*Real.exp (-δ)^n := by
  let l:=n+(m+1)
  have lp:0<(l:ℝ):=by unfold l;positivity
  have l1:1≤(l:ℝ):=by unfold l;exact_mod_cast (show 1≤n+(m+1) by omega)
  have hcos:|Real.cos (l*θ)|≤1:=Real.abs_cos_le_one _
  have hn:|Real.cos (l*θ)|/(l:ℝ)≤1:=by
    apply (div_le_iff₀ lp).mpr;simpa using hcos.trans l1
  change ‖harmonicTerm θ s l‖≤_
  unfold harmonicTerm
  simp only [Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg lp.le,
    abs_of_nonneg (Real.exp_pos _).le]
  have hp:Real.exp ((l:ℝ)*(-s))≤Real.exp (-s)*Real.exp (-δ)^m*Real.exp (-δ)^n:=by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold l;push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg (α:=ℝ) m),
      mul_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg (α:=ℝ) n)]
  exact (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans (by simpa using hp)

theorem harmonic_tail {δ s:ℝ}(hd:0<δ)(hs:δ≤s)(θ:ℝ)(m:ℕ):
    |shortLog θ s-harmonicCut θ s m|≤tailFactor δ m*Real.exp (-s):=by
  let q:=Real.exp (-δ)
  let B:=Real.exp (-s)*q^m
  have qp:0<q:=Real.exp_pos _
  have q1:q<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have sumq:Summable (fun n:ℕ=> B*q^n):=(summable_geometric_of_lt_one qp.le q1).mul_left _
  have ht:=fun n=>harmonic_term_tail hd hs θ m n
  have summ:Summable (fun n:ℕ=>‖harmonicTerm θ s (n+(m+1))‖):=
    sumq.of_nonneg_of_le (fun _=>norm_nonneg _) ht
  have h:=real_log_series (θ:=θ) (s:=-s) (neg_lt_zero.mpr (hd.trans_le hs))
  have ha:HasSum (harmonicTerm θ s) (realLog θ (-s)):=h
  have eq:shortLog θ s-harmonicCut θ s m= -(∑'n:ℕ,harmonicTerm θ s (n+(m+1))):=by
    unfold shortLog harmonicCut
    have hh:=ha.summable.sum_add_tsum_nat_add (m+1)
    rw [ha.tsum_eq] at hh
    unfold realLog at hh
    linarith
  rw [eq,abs_neg,←Real.norm_eq_abs]
  calc
    _≤∑'n:ℕ,‖harmonicTerm θ s (n+(m+1))‖:=norm_tsum_le_tsum_norm summ
    _≤∑'n:ℕ,B*q^n:=summ.tsum_mono sumq ht
    _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one qp.le q1];unfold B tailFactor q;ring

theorem tailFactor_nonneg {δ:ℝ}(hd:0<δ)(m:ℕ):0≤tailFactor δ m:=
  div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)).le)

theorem tailFactor_vanish {δ:ℝ}(hd:0<δ):Tendsto (tailFactor δ) atTop (𝓝 0):=by
  unfold tailFactor
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-δ)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).div_const (1-Real.exp (-δ))

def actualCutLog {N:ℕ}(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ):ℝ:=
  (∑i,∑j,if δ≤a*|rpart w i-rpart w j| then
    shortLog (θ i j) (a*|rpart w i-rpart w j|) else 0)/scaleV N
def actualCutHarmonic {N:ℕ}(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ)(m:ℕ):ℝ:=
  (∑i,∑j,if δ≤a*|rpart w i-rpart w j| then
    harmonicCut (θ i j) (a*|rpart w i-rpart w j|) m else 0)/scaleV N

theorem actual_cut_approx {N:ℕ}{w:Point N}(S:State 1 w)(hn:0<N)
    (θ:Fin N→Fin N→ℝ){a δ:ℝ}(ha:0<a)(hd:0<δ)(m:ℕ):
    |actualCutLog w θ a δ-actualCutHarmonic w θ a δ m|≤tailFactor δ m*cloudBound a := by
  let d:=fun i j:Fin N=>a*|rpart w i-rpart w j|
  let f:=fun i j=>if δ≤d i j then shortLog (θ i j) (d i j) else 0
  let g:=fun i j=>if δ≤d i j then harmonicCut (θ i j) (d i j) m else 0
  have hpos:0<scaleV N:=by unfold scaleV;positivity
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
  unfold actualCutLog actualCutHarmonic
  change |(∑i,∑j,f i j)/scaleV N-(∑i,∑j,g i j)/scaleV N|≤_
  rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos hpos]
  simp_rw [←sum_sub_distrib]
  have ht := div_le_div_of_nonneg_right hsum hpos.le
  rw [mul_div_assoc] at ht
  apply ht.trans
  exact mul_le_mul_of_nonneg_left (by simpa [scaleV,d,neg_mul] using actual_exp_bound S hn ha) (tailFactor_nonneg hd m)


/-- Uniform harmonic tails promote any sequence of proved fixed-band
finite-mode limits to the exact cutoff logarithm. -/
theorem cutoff_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))
    (θ:∀N,Fin N→Fin N→ℝ){a δ:ℝ}(ha:0<a)(hd:0<δ)
    (L:ℕ→ℝ)(ell:ℝ)
    (hmode:∀m,Tendsto (fun N=>actualCutHarmonic (w N) (θ N) a δ m) atTop (𝓝 (L m)))
    (hL:Tendsto L atTop (𝓝 ell)):
    Tendsto (fun N=>actualCutLog (w N) (θ N) a δ) atTop (𝓝 ell) := by
  have ht:Tendsto (fun m=>tailFactor δ m*cloudBound a) atTop (𝓝 0):=by
    simpa using (tailFactor_vanish hd).mul_const (cloudBound a)
  rw [Metric.tendsto_nhds] at hL ⊢
  intro ε ep
  have htail:∀ᶠ m in atTop,tailFactor δ m*cloudBound a<ε/3:=
    ht.eventually_lt_const (by positivity)
  have hL' := hL (ε/3) (by positivity)
  obtain ⟨m,hmTail,hmL⟩ := (htail.and hL').exists
  have hM := Metric.tendsto_nhds.mp (hmode m) (ε/3) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),hM] with N hN hM
  have ha0:|actualCutLog (w N) (θ N) a δ-actualCutHarmonic (w N) (θ N) a δ m|<ε/3:=
    (actual_cut_approx (S N) hN (θ N) ha hd m).trans_lt hmTail
  rw [Real.dist_eq] at *
  calc
    _=|(actualCutLog (w N) (θ N) a δ-actualCutHarmonic (w N) (θ N) a δ m)+
      (actualCutHarmonic (w N) (θ N) a δ m-L m)+(L m-ell)|:=by congr 1;ring
    _≤|actualCutLog (w N) (θ N) a δ-actualCutHarmonic (w N) (θ N) a δ m|+
      |actualCutHarmonic (w N) (θ N) a δ m-L m|+|L m-ell|:=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _<ε:=by linarith


def cutMode {N:ℕ}(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ)(n:ℕ):ℝ :=
  (∑i,∑j,if δ≤a*|rpart w i-rpart w j| then
    harmonicTerm (θ i j) (a*|rpart w i-rpart w j|) n else 0)/scaleV N

theorem cut_harmonic_modes {N:ℕ}(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ)(m:ℕ):
    actualCutHarmonic w θ a δ m= -(∑n∈range (m+1),cutMode w θ a δ n) := by
  unfold actualCutHarmonic harmonicCut cutMode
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
  change -((∑i,∑j,∑n∈range (m+1),F i j n)/scaleV N)=
    -(∑n∈range (m+1),(∑i,∑j,F i j n)/scaleV N)
  rw [hs,sum_div]

/-- The actual cutoff log is the negative sum of its supplied single-mode
limits; the uniform tail checks the exchange of the infinite series. -/
theorem cutoff_limit_from_modes (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))
    (θ:∀N,Fin N→Fin N→ℝ){a δ:ℝ}(ha:0<a)(hd:0<δ)
    (L:ℕ→ℝ)(hLs:Summable L)
    (hmode:∀n,Tendsto (fun N=>cutMode (w N) (θ N) a δ n) atTop (𝓝 (L n))):
    Tendsto (fun N=>actualCutLog (w N) (θ N) a δ) atTop (𝓝 (-(∑'n,L n))) := by
  apply cutoff_limit w S θ ha hd (fun m=>-(∑n∈range (m+1),L n))
  · intro m
    simpa only [cut_harmonic_modes] using
      (tendsto_finsetSum (range (m+1)) (fun n _=>hmode n)).neg
  · have hs:=hLs.hasSum.tendsto_sum_nat
    have hm:Tendsto (fun n:ℕ=>n+1) atTop atTop:=tendsto_add_atTop_nat 1
    exact (hs.comp hm).neg

#print axioms harmonic_tail
#print axioms actual_cut_approx
#print axioms cutoff_limit
#print axioms cutoff_limit_from_modes
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
