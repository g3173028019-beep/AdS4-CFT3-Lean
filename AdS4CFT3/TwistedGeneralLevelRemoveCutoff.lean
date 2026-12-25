import AdS4CFT3.TwistedGeneralLevelUI
/-! Removal of the singular microscopic cutoff for the true general-level
weight; the chosen diagonal cutoff is allowed to shrink with rank. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
def levelOffdiagLog {N:ℕ}(C:ℕ)(w:Point N)(θ:Fin N→Fin N→ℝ)(a:ℝ):ℝ:=
  (∑i,∑j,if i=j then 0 else shortLog (θ i j) (a*|rpart w i-rpart w j|))/levelScaleV C N
theorem level_cutoff_error {N:ℕ}(C:ℕ)(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ)(hd:0<δ):
    |levelOffdiagLog C w θ a-levelActualCutLog C w θ a δ|≤
      (∑i,∑j∈nearMask w a δ i,|shortLog (θ i j) (a*|rpart w i-rpart w j|)|)/levelScaleV C N := by
  unfold levelOffdiagLog levelActualCutLog
  rw [←sub_div,abs_div,show |levelScaleV C N|=levelScaleV C N from abs_of_nonneg (by unfold levelScaleV levelWidth; positivity),←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  have eq(i j:Fin N):((if i=j then 0 else shortLog (θ i j) (a*|rpart w i-rpart w j|))-
      (if δ≤a*|rpart w i-rpart w j| then shortLog (θ i j) (a*|rpart w i-rpart w j|) else 0))=
    (if i≠j ∧ a*|rpart w i-rpart w j|<δ then shortLog (θ i j) (a*|rpart w i-rpart w j|) else 0):=by
    by_cases h:i=j
    · subst j;simp [not_le.mpr hd]
    · by_cases ha:δ≤a*|rpart w i-rpart w j|
      · simp [h,ha,not_lt_of_ge ha]
      · simp [h,ha,lt_of_not_ge ha]
  simp_rw [eq]
  apply div_le_div_of_nonneg_right _ (by unfold levelScaleV levelWidth; positivity)
  rw [←Real.norm_eq_abs]
  calc
    _≤∑i:Fin N,‖∑j:Fin N,if i≠j ∧ a*|rpart w i-rpart w j|<δ then shortLog (θ i j) (a*|rpart w i-rpart w j|) else 0‖:=norm_sum_le _ _
    _≤∑i:Fin N,∑j:Fin N,‖if i≠j ∧ a*|rpart w i-rpart w j|<δ then shortLog (θ i j) (a*|rpart w i-rpart w j|) else 0‖:=
      sum_le_sum (fun i _=>norm_sum_le _ _)
    _=_:=by simp_rw [Real.norm_eq_abs,apply_ite abs,abs_zero,←sum_filter];rfl

theorem level_nearMask_mass_limit (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N)){a:ℝ}(ha:0<a)
    (K:ℕ→ℕ)(hK:Tendsto K atTop atTop):
    Tendsto (fun N=>levelSelectionMass C (nearMask (w N) a (cutoffRadius (K N)))) atTop (𝓝 0) := by
  have lim:Tendsto (fun N=>cutoffRadius (K N)/a) atTop (𝓝 0):=by
    simpa using (cutoffRadius_zero.comp hK).div_const a
  have H:=level_actual_collisions_vanish C cp w S (fun N=>cutoffRadius (K N)/a) lim
  apply squeeze_zero _ _ H
  · intro N;unfold levelSelectionMass levelScaleV levelWidth;positivity
  · intro N
    apply div_le_div_of_nonneg_right _ (by unfold levelScaleV levelWidth;positivity)
    -- The diagonal is harmless: the mask is a subset of the full neighbor count.
    change (∑i:Fin N,((nearMask (w N) a (cutoffRadius (K N)) i).card:ℝ))≤
      ∑i:Fin N,∑j:Fin N,((1:ℝ)*(if |rpart (w N) i-rpart (w N) j|≤cutoffRadius (K N)/a then 1 else 0))
    simp only [one_mul]
    apply sum_le_sum
    intro i _
    unfold nearMask
    rw [←sum_boole]
    apply sum_le_sum
    intro j _
    by_cases h:i≠j ∧ a*|rpart (w N) i-rpart (w N) j|<cutoffRadius (K N)
    · have H:|rpart (w N) i-rpart (w N) j|≤cutoffRadius (K N)/a:=
        le_of_lt ((lt_div_iff₀ ha).2 (by simpa [mul_comm] using h.2))
      rw [if_pos h,if_pos H]
    · rw [if_neg h]
      split <;>norm_num

theorem level_near_chiral_vector (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N))
    (K:ℕ→ℕ)(hK:Tendsto K atTop atTop):
    Tendsto (fun N=>levelOffdiagLog C (w N) (chiralAngle (w N)) 2-
      levelActualCutLog C (w N) (chiralAngle (w N)) 2 (cutoffRadius (K N))) atTop (𝓝 0) ∧
    Tendsto (fun N=>levelOffdiagLog C (w N) (vectorAngle (w N)) 1-
      levelActualCutLog C (w N) (vectorAngle (w N)) 1 (cutoffRadius (K N))) atTop (𝓝 0) := by
  have aux(a:ℝ)(ha:1≤a):
      Tendsto (fun N=>selectedChiralLog (w N) (nearMask (w N) a (cutoffRadius (K N)))/levelScaleV C N) atTop (𝓝 0) ∧
      Tendsto (fun N=>selectedVectorLog (w N) (nearMask (w N) a (cutoffRadius (K N)))/levelScaleV C N) atTop (𝓝 0) := by
    apply level_sparse_chiral_vector C cp w S _
    · intro N i j h;exact (mem_filter.mp h).2.1
    · intro N i j h
      have H: a*|rpart (w N) i-rpart (w N) j|<cutoffRadius (K N):=(mem_filter.mp h).2.2
      nlinarith [cutoffRadius_le_one (K N),mul_nonneg (sub_nonneg.mpr ha) (abs_nonneg (rpart (w N) i-rpart (w N) j))]
    · exact level_nearMask_mass_limit C cp w S (zero_lt_one.trans_le ha) K hK
  constructor
  · apply squeeze_zero_norm _ (aux 2 (by norm_num)).1
    intro N
    rw [Real.norm_eq_abs]
    exact level_cutoff_error C _ _ _ _ (cutoffRadius_pos (K N))
  · apply squeeze_zero_norm _ (aux 1 le_rfl).2
    intro N
    rw [Real.norm_eq_abs]
    simpa [vectorAngle,selectedVectorLog] using level_cutoff_error C (w N) (vectorAngle (w N)) 1 _ (cutoffRadius_pos (K N))

theorem level_chiral_remove_cutoff (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N))
    (L:ℕ→ℝ)(ell:ℝ)
    (hcut:∀k,Tendsto (fun N=>levelActualCutLog C (w N) (chiralAngle (w N)) 2 (cutoffRadius k)) atTop (𝓝 (L k)))
    (hL:Tendsto L atTop (𝓝 ell)):
    Tendsto (fun N=>levelOffdiagLog C (w N) (chiralAngle (w N)) 2) atTop (𝓝 ell) :=
  diagonal_cutoff _ _ L ell hcut hL (fun K hK=>(level_near_chiral_vector C cp w S K hK).1)

theorem level_vector_remove_cutoff (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N))
    (L:ℕ→ℝ)(ell:ℝ)
    (hcut:∀k,Tendsto (fun N=>levelActualCutLog C (w N) (vectorAngle (w N)) 1 (cutoffRadius k)) atTop (𝓝 (L k)))
    (hL:Tendsto L atTop (𝓝 ell)):
    Tendsto (fun N=>levelOffdiagLog C (w N) (vectorAngle (w N)) 1) atTop (𝓝 ell) :=
  diagonal_cutoff _ _ L ell hcut hL (fun K hK=>(level_near_chiral_vector C cp w S K hK).2)



#print axioms level_chiral_remove_cutoff
#print axioms level_vector_remove_cutoff
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
