import AdS4CFT3.TwistedGeneralLevelChiralForce
import AdS4CFT3.TwistedVacuumChiralClearance
/-! Vanishing normalized chiral clearance entropy on sparse selections,
for the true finite general-level branch. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset Set
open scoped Topology
theorem level_repulsion_log_nonneg {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i j:Fin N):0≤log (1/repulsionE w i j):=log_nonneg ((le_div_iff₀ (level_repulsionE_pos S i j)).mpr (by rw [one_mul];exact min_le_left ..))
theorem level_pair_clearance_est {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i j:Fin N){h:ℝ}(hp:0<h)(hh:h≤1):
    log (1/repulsionE w i j)≤log chiralC+1/h+(if i∈wallRows w h then |A (rpart w i-rpart w j) (apart w i+apart w j)| else 0):=by
  let s:=|rpart w i-rpart w j|;let a:=apart w i+apart w j
  have ep:=level_repulsionE_pos S i j;have sp:0≤s:=abs_nonneg _
  have ac:=allowed_pair (angles S) i j
  have av:|a|<Real.pi/2:=abs_lt.mpr ac
  by_cases small:repulsionE w i j<h
  · have el:repulsionE w i j=s+(Real.pi/2-|a|):=by
      have k:repulsionE w i j<1:=small.trans_le hh;unfold repulsionE at k ⊢;rw [min_eq_right (by by_contra! z;rw [min_eq_left z.le] at k;linarith)];dsimp only [s,a];ring
    have er:wallMargin w i≤repulsionE w i j:=by
      rw [el];unfold wallMargin;dsimp only [a];linarith [abs_add_le (apart w i) (apart w j),abs_lt.mpr (angles S j),sp]
    have b:i∈wallRows w h:=mem_filter.mpr ⟨mem_univ _,er.trans small.le⟩
    have se:s≤1:=by linarith [el,av]
    have q:=short_den_force sp se ac
    have ev:A s a=A (rpart w i-rpart w j) (apart w i+apart w j):=by dsimp [s,a];rcases le_or_gt 0 (rpart w i-rpart w j) with n|n;rw [abs_of_nonneg n];rw [abs_of_neg n,A_even]
    rw [el,if_pos b];rw [ev] at q
    linarith only [q,one_div_pos.mpr hp]
  · have rr:1/repulsionE w i j≤1/h:=div_le_div_of_nonneg_left zero_le_one hp (le_of_not_gt small)
    have lo:log (1/repulsionE w i j)≤1/h:=by linarith only [log_le_sub_one_of_pos (one_div_pos.mpr ep),rr]
    have f:0≤(if i∈wallRows w h then |A (rpart w i-rpart w j) (apart w i+apart w j)| else 0):=by split <;>simp [abs_nonneg]
    linarith only [lo,f,log_nonneg chiralC_one]
def levelSelectionMass {N:ℕ}(K:ℕ)(U:Fin N→Finset (Fin N)):ℝ:=(∑i:Fin N,((U i).card:ℝ))/(levelScaleV K N)
def levelSelectionClearance {N:ℕ}(K:ℕ)(w:Point N)(U:Fin N→Finset (Fin N)):ℝ:=(∑i:Fin N,∑j∈U i,log (1/repulsionE w i j))/(levelScaleV K N)
theorem level_clearance_cut {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(U:Fin N→Finset (Fin N)){h:ℝ}(hp:0<h)(hh:h≤1):
    levelSelectionClearance K w U≤(log chiralC+1/h)*levelSelectionMass K U+levelMarkForce K (wallRows w h) w:=by
  let V:=wallRows w h;let B:=log chiralC+1/h;let Q:=fun i j=>|A (rpart w i-rpart w j) (apart w i+apart w j)|
  have inner(i:Fin N):(∑j∈U i,log (1/repulsionE w i j))≤B*((U i).card:ℝ)+(if i∈V then ∑j,Q i j else 0):=by
    have f:=sum_le_sum (s:=U i) (fun j _=>level_pair_clearance_est S i j hp hh)
    change _≤∑j∈U i,(B+if i∈V then Q i j else 0) at f;rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ B] at f
    by_cases k:i∈V
    · simp only [k,ite_true] at f ⊢;exact f.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>abs_nonneg _)))
    · simpa [k] using f
  have H:=sum_le_sum (s:=univ) (fun i _=>inner i);rw [sum_add_distrib,←mul_sum,←sum_filter] at H
  simp only [filter_mem_eq_inter,univ_inter] at H
  have D:=div_le_div_of_nonneg_right H (show 0≤levelScaleV K N by unfold levelScaleV levelWidth;positivity)
  rw [add_div,mul_div_assoc] at D;simpa [V,Q,B,levelSelectionClearance,levelSelectionMass,levelMarkForce] using D
theorem level_sparse_pair_clearance (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(U:(N:ℕ)→Fin N→Finset (Fin N))
    (van:Tendsto (fun N=>levelSelectionMass K (U N)) atTop (𝓝 0)):
    Tendsto (fun N=>levelSelectionClearance K (w N) (U N)) atTop (𝓝 0):=by
  let p:=fun N=>levelSelectionMass K (U N)
  have p0(N):0≤p N:=div_nonneg (sum_nonneg fun i _=>Nat.cast_nonneg _) (by unfold levelScaleV levelWidth;positivity)
  let h:=fun N:ℕ=>sqrt (p N+1/((N:ℝ)+1))
  have hp(N):0<h N:=Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (p0 N) (by positivity))
  have fl:Tendsto (fun N:ℕ=>1/((N:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hz:Tendsto h atTop (𝓝 0):=by simpa [h,p] using (van.add fl).sqrt
  have wall:Tendsto (fun N=>markMass (wallRows (w N) (h N))) atTop (𝓝 0):=by simpa only [wall_row_mass] using level_shrinking_wall_mass K kp w S h hz
  have f:=level_sparse_force_limit K kp w S (fun N=>wallRows (w N) (h N)) wall
  have z(N):0≤levelSelectionClearance K (w N) (U N):=div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>level_repulsion_log_nonneg (S N) i j) (by unfold levelScaleV levelWidth;positivity)
  apply squeeze_zero' (.of_forall z) _ (show Tendsto (fun N=>(log chiralC)*p N+h N+levelMarkForce K (wallRows (w N) (h N)) (w N)) atTop (𝓝 0) by simpa using ((van.const_mul (log chiralC)).add hz).add f)
  filter_upwards [hz.eventually_lt_const zero_lt_one] with N one
  have c:=level_clearance_cut kp (S N) (U N) (hp N) one.le
  have hs:(h N)^2=p N+1/((N:ℝ)+1):=Real.sq_sqrt (add_nonneg (p0 N) (by positivity))
  have pp:p N/h N≤h N:=(div_le_iff₀ (hp N)).mpr (by nlinarith [show 0≤1/((N:ℝ)+1) by positivity])
  change levelSelectionClearance K (w N) (U N)≤(log chiralC+1/h N)*p N+_ at c
  linarith only [c,show (1/h N)*p N≤h N by convert pp using 1 <;>ring]

#print axioms level_sparse_pair_clearance
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
