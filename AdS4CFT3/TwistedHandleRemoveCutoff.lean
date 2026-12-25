import AdS4CFT3.TwistedHandleHarmonicTail
import AdS4CFT3.TwistedVacuumChiralVectorUI
import AdS4CFT3.TwistedVacuumGlobalPairs
import Mathlib.Data.Nat.Find

/-! Removing the microscopic separation cutoff uses a diagonal choice of
cutoff slow enough for each fixed-cutoff limit and fast enough to shrink.
The sparse-pair lemma controls the true undamped logs on this sequence. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Filter
open scoped Topology

theorem diagonal_cutoff (F:ℕ→ℝ)(g:ℕ→ℕ→ℝ)(L:ℕ→ℝ)(ell:ℝ)
    (hg:∀k,Tendsto (g k) atTop (𝓝 (L k))) (hL:Tendsto L atTop (𝓝 ell))
    (hnear:∀K:ℕ→ℕ,Tendsto K atTop atTop→
      Tendsto (fun N=>F N-g (K N) N) atTop (𝓝 0)):
    Tendsto F atTop (𝓝 ell) := by
  classical
  let P:=fun N k:ℕ=>|g k N-L k|<1/((k:ℝ)+1)
  let K:=fun N:ℕ=>Nat.findGreatest (P N) N
  have H(k:ℕ):∀ᶠ N in atTop,P N k:=by
    have h:=Metric.tendsto_nhds.mp (hg k) (1/((k:ℝ)+1)) (by positivity)
    simpa [P,Real.dist_eq] using h
  have hK:Tendsto K atTop atTop:=by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [H k,eventually_ge_atTop k] with N h₁ h₂
    exact Nat.le_findGreatest h₂ h₁
  have hp:∀ᶠ N in atTop,P N (K N):=(H 0).mono fun N h=>Nat.findGreatest_spec (Nat.zero_le N) h
  have H2:Tendsto (fun N=>1/((K N:ℝ)+1)) atTop (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hK
  have err:Tendsto (fun N=>g (K N) N-L (K N)) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ H2
    filter_upwards [hp] with N h
    rw [Real.norm_eq_abs]
    exact h.le
  have hg':Tendsto (fun N=>g (K N) N) atTop (𝓝 ell):=by
    have x:=err.add (hL.comp hK)
    simpa [Function.comp_def] using x
  have h:= (hnear K hK).add hg'
  simpa using h

def cutoffRadius (k:ℕ):ℝ:=1/((k:ℝ)+1)
theorem cutoffRadius_pos (k:ℕ):0<cutoffRadius k:=by unfold cutoffRadius;positivity
theorem cutoffRadius_le_one (k:ℕ):cutoffRadius k≤1:=by unfold cutoffRadius;rw [div_le_one (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) k]
theorem cutoffRadius_zero:Tendsto cutoffRadius atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat

def offdiagLog {N:ℕ}(w:Point N)(θ:Fin N→Fin N→ℝ)(a:ℝ):ℝ:=
  (∑i,∑j,if i=j then 0 else shortLog (θ i j) (a*|rpart w i-rpart w j|))/scaleV N
def nearMask {N:ℕ}(w:Point N)(a δ:ℝ)(i:Fin N):Finset (Fin N):=
  univ.filter (fun j=>i≠j ∧ a*|rpart w i-rpart w j|<δ)

theorem cutoff_error {N:ℕ}(w:Point N)(θ:Fin N→Fin N→ℝ)(a δ:ℝ)(hd:0<δ):
    |offdiagLog w θ a-actualCutLog w θ a δ|≤
      (∑i,∑j∈nearMask w a δ i,|shortLog (θ i j) (a*|rpart w i-rpart w j|)|)/scaleV N := by
  unfold offdiagLog actualCutLog
  rw [←sub_div,abs_div,show |scaleV N|=scaleV N from abs_of_nonneg (by unfold scaleV; positivity),←sum_sub_distrib]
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
  apply div_le_div_of_nonneg_right _ (by unfold scaleV; positivity)
  rw [←Real.norm_eq_abs]
  calc
    _≤∑i:Fin N,‖∑j:Fin N,if i≠j ∧ a*|rpart w i-rpart w j|<δ then shortLog (θ i j) (a*|rpart w i-rpart w j|) else 0‖:=norm_sum_le _ _
    _≤∑i:Fin N,∑j:Fin N,‖if i≠j ∧ a*|rpart w i-rpart w j|<δ then shortLog (θ i j) (a*|rpart w i-rpart w j|) else 0‖:=
      sum_le_sum (fun i _=>norm_sum_le _ _)
    _=_:=by simp_rw [Real.norm_eq_abs,apply_ite abs,abs_zero,←sum_filter];rfl

theorem nearMask_mass_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)){a:ℝ}(ha:0<a)
    (K:ℕ→ℕ)(hK:Tendsto K atTop atTop):
    Tendsto (fun N=>selectionMass (nearMask (w N) a (cutoffRadius (K N)))) atTop (𝓝 0) := by
  have lim:Tendsto (fun N=>cutoffRadius (K N)/a) atTop (𝓝 0):=by
    simpa using (cutoffRadius_zero.comp hK).div_const a
  have H:=actual_collisions_vanish w S (fun N=>cutoffRadius (K N)/a) lim
  apply squeeze_zero _ _ H
  · intro N;unfold selectionMass;positivity
  · intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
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

def chiralAngle {N:ℕ}(w:Point N)(i j:Fin N):ℝ:=Real.pi+2*(apart w i+apart w j)
def vectorAngle {N:ℕ}(w:Point N)(i j:Fin N):ℝ:=apart w j-apart w i

theorem near_chiral_vector (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))
    (K:ℕ→ℕ)(hK:Tendsto K atTop atTop):
    Tendsto (fun N=>offdiagLog (w N) (chiralAngle (w N)) 2-
      actualCutLog (w N) (chiralAngle (w N)) 2 (cutoffRadius (K N))) atTop (𝓝 0) ∧
    Tendsto (fun N=>offdiagLog (w N) (vectorAngle (w N)) 1-
      actualCutLog (w N) (vectorAngle (w N)) 1 (cutoffRadius (K N))) atTop (𝓝 0) := by
  have aux(a:ℝ)(ha:1≤a):
      Tendsto (fun N=>selectedChiralLog (w N) (nearMask (w N) a (cutoffRadius (K N)))/scaleV N) atTop (𝓝 0) ∧
      Tendsto (fun N=>selectedVectorLog (w N) (nearMask (w N) a (cutoffRadius (K N)))/scaleV N) atTop (𝓝 0) := by
    apply sparse_chiral_vector w S _
    · intro N i j h;exact (mem_filter.mp h).2.1
    · intro N i j h
      have H: a*|rpart (w N) i-rpart (w N) j|<cutoffRadius (K N):=(mem_filter.mp h).2.2
      nlinarith [cutoffRadius_le_one (K N),mul_nonneg (sub_nonneg.mpr ha) (abs_nonneg (rpart (w N) i-rpart (w N) j))]
    · exact nearMask_mass_limit w S (zero_lt_one.trans_le ha) K hK
  constructor
  · apply squeeze_zero_norm _ (aux 2 (by norm_num)).1
    intro N
    rw [Real.norm_eq_abs]
    exact cutoff_error _ _ _ _ (cutoffRadius_pos (K N))
  · apply squeeze_zero_norm _ (aux 1 le_rfl).2
    intro N
    rw [Real.norm_eq_abs]
    simpa [vectorAngle,selectedVectorLog] using cutoff_error (w N) (vectorAngle (w N)) 1 _ (cutoffRadius_pos (K N))

theorem chiral_remove_cutoff (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))
    (L:ℕ→ℝ)(ell:ℝ)
    (hcut:∀k,Tendsto (fun N=>actualCutLog (w N) (chiralAngle (w N)) 2 (cutoffRadius k)) atTop (𝓝 (L k)))
    (hL:Tendsto L atTop (𝓝 ell)):
    Tendsto (fun N=>offdiagLog (w N) (chiralAngle (w N)) 2) atTop (𝓝 ell) :=
  diagonal_cutoff _ _ L ell hcut hL (fun K hK=>(near_chiral_vector w S K hK).1)

theorem vector_remove_cutoff (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))
    (L:ℕ→ℝ)(ell:ℝ)
    (hcut:∀k,Tendsto (fun N=>actualCutLog (w N) (vectorAngle (w N)) 1 (cutoffRadius k)) atTop (𝓝 (L k)))
    (hL:Tendsto L atTop (𝓝 ell)):
    Tendsto (fun N=>offdiagLog (w N) (vectorAngle (w N)) 1) atTop (𝓝 ell) :=
  diagonal_cutoff _ _ L ell hcut hL (fun K hK=>(near_chiral_vector w S K hK).2)


theorem ordered_sum_eq_double {N:ℕ}(f:Fin N→Fin N→ℝ)(sym:∀i j,f i j=f j i):
    (∑i,∑j,if i=j then (0:ℝ) else f i j)=2*(∑i,∑j,if i < j then f i j else 0) := by
  let g:=fun i j:Fin N=>if i=j then (0:ℝ) else f i j
  rw [square_split_fin g]
  have hdiag:(∑i:Fin N,g i i)=0:=by unfold g;simp
  rw [hdiag,zero_add]
  have h:∀i j:Fin N,(if i < j then g i j+g j i else 0)=2*(if i < j then f i j else 0):=by
    intro i j
    by_cases hh:i<j
    · simp [g,hh,hh.ne,hh.ne',sym i j];ring
    · simp [hh]
  simp_rw [h,←mul_sum]

theorem actual_handle_decompose {N:ℕ}{w:Point N}(S:State 1 w):
    Real.log ‖handleAt 1 (hol w)‖/scaleV N=
      2*(Real.log ‖(jMatrix 1 (G (hol w))).det‖/scaleV N+
        actualDiagonal w/scaleV N+
        offdiagLog w (chiralAngle w) 2 -2*offdiagLog w (vectorAngle w) 1) := by
  let f:=fun i j:Fin N=>shortLog (chiralAngle w i j) (2*|rpart w i-rpart w j|)
  let g:=fun i j:Fin N=>shortLog (vectorAngle w i j) (|rpart w i-rpart w j|)
  have hf:∀i j,f i j=f j i:=by
    intro i j;unfold f chiralAngle;rw [add_comm (apart w i),abs_sub_comm]
  have hg:∀i j,g i j=g j i:=by
    intro i j;unfold g vectorAngle shortLog
    rw [abs_sub_comm (rpart w j) (rpart w i),show apart w i-apart w j= -(apart w j-apart w i) by ring,RadialBethe.node_neg_norm]
  rw [actual_weight_log S]
  unfold actualDiagonal offdiagLog
  change 2*(Real.log ‖(jMatrix 1 (G (hol w))).det‖+(∑i:Fin N,Real.log (2*Real.cos (2*apart w i)))+
    ∑i:Fin N,∑j:Fin N,if i < j then 2*f i j-4*g i j else 0)/scaleV N=_
  have H:∀i j:Fin N,(if i < j then 2*f i j-4*g i j else 0)=
      2*(if i < j then f i j else 0)-4*(if i < j then g i j else 0):=by intros;split_ifs <;>ring
  simp_rw [H,sum_sub_distrib,←mul_sum]
  rw [show (∑i:Fin N,∑j:Fin N,if i=j then 0 else
      shortLog (chiralAngle w i j) (2*|rpart w i-rpart w j|))=2*(∑i:Fin N,∑j:Fin N,if i < j then f i j else 0)
        from ordered_sum_eq_double f hf]
  rw [show (∑i:Fin N,∑j:Fin N,if i=j then 0 else
      shortLog (vectorAngle w i j) (1*|rpart w i-rpart w j|))=2*(∑i:Fin N,∑j:Fin N,if i < j then g i j else 0) by
        simp only [one_mul];exact ordered_sum_eq_double g hg]
  ring

theorem actual_handle_from_kernels (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(c v:ℝ)
    (hc:Tendsto (fun N=>offdiagLog (w N) (chiralAngle (w N)) 2) atTop (𝓝 c))
    (hv:Tendsto (fun N=>offdiagLog (w N) (vectorAngle (w N)) 1) atTop (𝓝 v)):
    Tendsto (fun N=>Real.log ‖handleAt 1 (hol (w N))‖/scaleV N) atTop (𝓝 (2*(c-2*v))) := by
  have H:=(((actual_determinant_negligible w S).add (actual_diagonal_negligible w S)).add hc).sub (hv.const_mul 2)
  have lim:=H.const_mul 2
  simp only [zero_add] at lim
  apply lim.congr
  intro N
  exact (actual_handle_decompose (S N)).symm

#print axioms chiral_remove_cutoff
#print axioms vector_remove_cutoff
#print axioms actual_handle_from_kernels
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
