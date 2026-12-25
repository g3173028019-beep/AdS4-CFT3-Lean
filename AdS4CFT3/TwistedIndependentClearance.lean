import AdS4CFT3.TwistedIndependentEscape
/-! # Quantitative two-wall clearance without an equal-flavor symmetry
If the diagonal force is bounded by ±M, the exact inverse Möbius formula
gives BOTH sine distances to the distinct walls at least
(cos α+cos β)/(1+exp M). The cutoffs then follow by the monotonicity
of arcsine, not by reflecting an asymmetric problem as if it were symmetric. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Finset Set Chamber Chamber.Homotopy
theorem diagEstimateCentered {N:ℕ}{p:Region}{w:Point N}{t δ R:ℝ}(d:0<δ)(dt:δ≤t)(R0:0≤R)
    (c C:ℝ)(C0:0≤C)
    (low:∀i j,c≤apart w i→ -C≤radK p (rpart w i-rpart w j) (apart w i+apart w j))
    (high:∀i j,apart w i≤c→ radK p (rpart w i-rpart w j) (apart w i+apart w j)≤C)
    (eq:∀i,rpart w i=t*(∑j,radK p (rpart w i-rpart w j) (apart w i+apart w j)))
    (rad:∀i,|rpart w i|≤R)(i:Fin N):
    |radK p 0 (2*apart w i)|≤R/δ+(N:ℝ)*C+C:=by
  let F:=fun j:Fin N=>radK p (rpart w i-rpart w j) (apart w i+apart w j)
  have tp:=d.trans_le dt
  have ss:|∑j,F j|≤R/δ:=by
    apply le_trans _ (div_le_div_of_nonneg_left R0 d dt);apply (le_div_iff₀ tp).mpr
    calc
      |∑j,F j| * t=|rpart w i|:=by rw [eq i,abs_mul,abs_of_pos tp,mul_comm]
      _≤R:=rad i
  have diag:F i=radK p 0 (2*apart w i):=by simp [F,two_mul]
  have A:0≤R/δ:=div_nonneg R0 d.le
  have Cn:0≤(N:ℝ)*C:=by positivity
  change |radK p 0 (2*apart w i)|≤R/δ+(N:ℝ)*C+C;rw [←diag]
  rcases le_total c (apart w i) with hi|hi
  · have lower(j:Fin N): -C≤F j:=low i j hi
    have v:=single_le_sum (s:=univ) (f:=fun j=>F j+C) (fun j _=>by linarith [lower j]) (mem_univ i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
    exact abs_le.mpr ⟨by linarith [lower i],by linarith [(abs_le.mp ss).2]⟩
  · have up(j:Fin N):F j≤C:=high i j hi
    have v:=single_le_sum (s:=univ) (f:=fun j=>C-F j) (fun j _=>by linarith [up j]) (mem_univ i)
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ss).1],by linarith [up i]⟩
theorem diagEstimate {N:ℕ}{p:Split}{w:Point N}{t δ R:ℝ}(d:0<δ)(dt:δ≤t)(R0:0≤R)
    (ang:∀j,apart w j∈Set.Ioo (lower p/2) (upper p/2))
    (eq:∀i,rpart w i=t*(∑j,radK p (rpart w i-rpart w j) (apart w i+apart w j)))
    (rad:∀i,|rpart w i|≤R)(i:Fin N):
    |radK p 0 (2*apart w i)|≤R/δ+(N:ℝ)*Independent.cap p+Independent.cap p:=by
  have half(i j:Fin N):allowed p (apart w i+apart w j):=⟨by linarith [(ang i).1,(ang j).1],by linarith [(ang i).2,(ang j).2]⟩
  apply diagEstimateCentered d dt R0 0 (Independent.cap p) (cap_nonneg p) _ _ eq rad i
  · intro i j hi;apply radial_lower (half i j) _ _;unfold Lcut;linarith [(ang j).1,(bounds p).1]
  · intro i j hi;apply radial_upper (half i j) _ _;unfold Hcut;linarith [(ang j).2,(bounds p).2]
private theorem diag_est {N:ℕ}{p:Split}{w:Point N}{t δ R:ℝ}(d:0<δ)(dt:δ≤t)(R0:0≤R)(S:mState p t w)
    (rad:∀i,|rpart w i|≤R)(i:Fin N):
    |radK p 0 (2*apart w i)|≤R/δ+(N:ℝ)*Independent.cap p+Independent.cap p:=
  diagEstimate d dt R0 (stateAngles S) (stateRadial S) rad i
def sineGap (p:Region)(M:ℝ):ℝ:=(a p+b p)/(1+Real.exp M)
theorem sineClearance {p:Region}{q M:ℝ}(h:allowed p q)(L:|radK p 0 q|≤M):
    -a p+sineGap p M≤Real.sin q ∧ Real.sin q≤b p-sineGap p M:=by
  have w:=abs_le.mp L;rw [diagonal_rad h] at w
  have s:=sin_range h
  have pA:0<a p+Real.sin q:=by linarith [s.1]
  have pB:0<b p-Real.sin q:=sub_pos.mpr s.2
  have u:=Real.exp_le_exp.mpr w.2;rw [Real.exp_log (div_pos pA pB)] at u
  have l:=Real.exp_le_exp.mpr (by linarith [w.1]:-Real.log ((a p+Real.sin q)/(b p-Real.sin q))≤M)
  rw [Real.exp_neg,Real.exp_log (div_pos pA pB),inv_div] at l
  have U:=(div_le_iff₀ pB).mp u;have V:=(div_le_iff₀ pA).mp l
  have den:0<1+Real.exp M:=by positivity
  have X:sineGap p M≤a p+Real.sin q:=by unfold sineGap;apply (div_le_iff₀ den).mpr;nlinarith
  have Y:sineGap p M≤b p-Real.sin q:=by unfold sineGap;apply (div_le_iff₀ den).mpr;nlinarith
  exact ⟨by linarith,by linarith⟩
theorem wallIntervals (p:Region)(M:ℝ):∃l u:ℝ,lower p/2<l ∧ u<upper p/2 ∧
    ∀q,allowed p (2*q)→|radK p 0 (2*q)|≤M→l≤q ∧ q≤u:=by
  let g:=sineGap p M
  have P:=sumpos p
  have gp:0<g:=div_pos P (by positivity)
  have gsum:g≤a p+b p:=by change (a p+b p)/(1+Real.exp M)≤a p+b p;apply div_le_self P.le;linarith [Real.exp_pos M]
  have lo:Real.sin (lower p)= -a p:=by unfold lower a;rw [neg_add_eq_sub,Real.sin_sub_pi_div_two]
  have up:Real.sin (upper p)=b p:=by unfold upper b;rw [Real.sin_pi_div_two_sub]
  have ar:Real.arcsin (-a p)=lower p:=by rw [←lo];apply Real.arcsin_sin <;>unfold lower <;>linarith [p.α0,p.απ,Real.pi_pos]
  have br:Real.arcsin (b p)=upper p:=by rw [←up];apply Real.arcsin_sin <;>unfold upper <;>linarith [p.β0,p.βπ,Real.pi_pos]
  have g1: -a p+g∈Set.Icc (-1:ℝ) 1:=⟨by linarith [a_le p],by linarith [b_le p]⟩
  have g2:b p-g∈Set.Icc (-1:ℝ) 1:=⟨by linarith [a_le p],by linarith [b_le p]⟩
  have l0:Real.arcsin (-a p)<Real.arcsin (-a p+g):=Real.strictMonoOn_arcsin ⟨by linarith [a_le p],by linarith [(abs_le.mp (abs_a_le p)).1]⟩ g1 (by linarith)
  have u0:Real.arcsin (b p-g)<Real.arcsin (b p):=Real.strictMonoOn_arcsin g2 ⟨by linarith [(abs_le.mp (abs_b_le p)).1],b_le p⟩ (by linarith)
  rw [ar] at l0;rw [br] at u0
  refine ⟨Real.arcsin (-a p+g)/2,Real.arcsin (b p-g)/2,by linarith,by linarith,?_⟩;intro q ok bound
  have gap:=sineClearance ok bound
  have v:=angles ok;have l:=Real.arcsin_le_arcsin gap.1;have u:=Real.arcsin_le_arcsin gap.2
  rw [Real.arcsin_sin v.1.le v.2.le] at l u
  change Real.arcsin (-a p+g)≤2*q at l;change 2*q≤Real.arcsin (b p-g) at u
  exact ⟨by linarith,by linarith⟩
theorem angularClearance (N:ℕ)(p:Split){δ:ℝ}(d:0<δ):
    ∃l u:ℝ,lower p/2<l ∧ u<upper p/2 ∧ ∀{t:ℝ}{w:Point N},t∈Set.Icc δ 1→mState p t w→∀i,l≤apart w i ∧ apart w i≤u:=by
  obtain ⟨R,R0,rad⟩:=radialBound N p
  let M:=R/δ+(N:ℝ)*Independent.cap p+Independent.cap p
  obtain ⟨l,u,l0,u0,H⟩:=wallIntervals p M
  refine ⟨l,u,l0,u0,?_⟩;intro t w ht S i
  exact H _ (by simpa only [two_mul] using halfOk S i i) (diag_est d ht.1 R0 S (rad ⟨d.le.trans ht.1,ht.2⟩ S) i)
#print axioms angularClearance
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
