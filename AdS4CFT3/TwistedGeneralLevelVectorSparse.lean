import AdS4CFT3.TwistedGeneralLevelVectorLog
import AdS4CFT3.TwistedVectorSparseLimit
/-! Singular vector uniform integrability at any fixed positive level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Filter
open scoped Topology
theorem level_selectedEdge_nonneg {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(U:Fin N→Finset (Fin N)):
    0≤selectedEdgeLog w U:=by
  unfold selectedEdgeLog
  apply sum_nonneg;intro i _
  apply sum_nonneg;intro j _
  apply Real.log_nonneg
  exact (le_div_iff₀ (level_repulsionE_pos S i j)).mpr (by rw [one_mul]; exact min_le_left ..)

theorem level_selected_vector_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(U:Fin N→Finset (Fin N))
    (hdiag:∀i j,j∈U i→i≠j)(hnear:∀i j,j∈U i→|rpart w i-rpart w j|≤1)
    (hM:0<selectedMass U):
    selectedVectorLog w U≤selectedMass U*(levelVectorConst K+2+
      Real.log (1+(∑i,localCrowd w i)/selectedMass U))+selectedEdgeLog w U:=by
  have H:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=U i) (fun j hj=>level_vector_log_cost kp S (hdiag i j hj) (hnear i j hj)))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at H
  have e:=AdS4CFT3.TwistedVectorEntropy.selected_pair_entropy U (localCrowd w)
    (fun i j h=>(hdiag i j h).symm) (fun i=>(localCrowd_pos w i).le) hM
  unfold selectedVectorLog selectedMass selectedEdgeLog at *
  linarith

theorem level_vector_sparse_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))
    (U:∀N,Fin N→Finset (Fin N))
    (hdiag:∀N i j,j∈U N i→i≠j)(hnear:∀N i j,j∈U N i→|rpart (w N) i-rpart (w N) j|≤1)
    (hM:Tendsto (fun N=>selectedMass (U N)/levelScaleV K N) atTop (𝓝 0))
    (hE:Tendsto (fun N=>selectedEdgeLog (w N) (U N)/levelScaleV K N) atTop (𝓝 0)):
    Tendsto (fun N=>selectedVectorLog (w N) (U N)/levelScaleV K N) atTop (𝓝 0) := by
  let C:=1+max 0 (levelCloudBound K 1)
  let x:=fun N=>selectedMass (U N)/levelScaleV K N
  have cp:0<C:=by unfold C; positivity
  have hx0:Tendsto x atTop (𝓝 0):=hM
  have hxlog:Tendsto (fun N=>x N*Real.log (x N)) atTop (𝓝 0):=
    by simpa [Function.comp_def] using Real.continuous_mul_log.continuousAt.tendsto.comp hx0
  have hxsmall : ∀ᶠ N in atTop, x N≤1 := hx0.eventually_le_const (by norm_num : (0:ℝ)<1)
  have H: Tendsto (fun N=>x N*(levelVectorConst K+2+Real.log (1+C))-x N*Real.log (x N)+
       selectedEdgeLog (w N) (U N)/levelScaleV K N) atTop (𝓝 0):=by
    simpa using ((hx0.mul_const (levelVectorConst K+2+Real.log (1+C))).sub hxlog).add hE
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (selectedVector_nonneg _ _) (by unfold levelScaleV levelWidth;positivity))) _ H
  filter_upwards [eventually_gt_atTop (0:ℕ),hxsmall] with N hN hx1
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have vp:0<levelScaleV K N:=by unfold levelScaleV levelWidth;positivity
  have hE0:0≤selectedEdgeLog (w N) (U N)/levelScaleV K N:=div_nonneg (level_selectedEdge_nonneg (S N) _) vp.le
  by_cases hm:selectedMass (U N)=0
  · rw [selected_zero _ _ hm]
    have hxz:x N=0:=by unfold x; rw [hm,zero_div]
    rw [hxz];simp;exact hE0
  have Mp:0<selectedMass (U N):=lt_of_le_of_ne (selectedMass_nonneg _) (Ne.symm hm)
  have xp:0<x N:=div_pos Mp vp
  let B:=∑i,localCrowd (w N) i
  have c0:0≤B:=sum_nonneg (fun i _=>(localCrowd_pos (w N) i).le)
  have crowd:B/levelScaleV K N≤C:=by
    unfold B C
    exact (level_actual_total_crowd kp (S N) hN).trans (add_le_add le_rfl (le_max_right ..))
  have l:Real.log (1+B/selectedMass (U N))≤Real.log (1+C)-Real.log (x N):=by
    rw [←Real.log_div (by positivity) xp.ne']
    apply Real.log_le_log (by positivity)
    apply (le_div_iff₀ xp).mpr
    have eq:(1+B/selectedMass (U N))*x N=x N+B/levelScaleV K N:=by
      unfold x;field_simp [Mp.ne',vp.ne']
    rw [eq]
    linarith
  have h := level_selected_vector_bound kp (S N) (U N) (hdiag N) (hnear N) Mp
  have h' := div_le_div_of_nonneg_right h vp.le
  rw [add_div, mul_div_assoc] at h'
  have h'': selectedVectorLog (w N) (U N)/levelScaleV K N ≤
      x N*(levelVectorConst K+2+Real.log (1+B/selectedMass (U N)))+selectedEdgeLog (w N) (U N)/levelScaleV K N := by
    convert h' using 1 <;> unfold x B <;> ring
  clear h'
  -- Keep both powers of the logarithmic correction multiplied by selected mass.
  have H': x N*(levelVectorConst K+2+Real.log (1+B/selectedMass (U N))) ≤ x N*(levelVectorConst K+2+(Real.log (1+C)-Real.log (x N))) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl l) xp.le
  linarith only [h'',H']


#print axioms level_vector_sparse_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
