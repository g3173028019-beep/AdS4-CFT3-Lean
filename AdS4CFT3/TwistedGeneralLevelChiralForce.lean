import AdS4CFT3.TwistedGeneralLevelVectorSparse
import AdS4CFT3.TwistedVacuumChiralForce
/-! Singular chiral force of any shrinking marked population at fixed
level, using the exact original Chern-Simons force balance. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Filter
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
theorem level_force_row_total {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i:Fin N):
    (∑j,|A (rpart w i-rpart w j) (apart w i+apart w j)|)≤(K:ℝ)*|rpart w i|+4*wallSlope*∑j,exp (-|rpart w i-rpart w j|):=by
  let s:=fun j=>rpart w i-rpart w j;let a:=apart w
  have eq0:=real_eq S i
  change rpart w i=(K:ℝ)⁻¹*(∑j,A (s j) (a i+a j)) at eq0
  have kr:(K:ℝ)≠0:=by exact_mod_cast kp.ne'
  rw [←mul_comm,←div_eq_mul_inv] at eq0
  have eq:(K:ℝ)*rpart w i=∑j,A (s j) (a i+a j):=by simpa [mul_comm] using (eq_div_iff kr).mp eq0
  rcases le_or_gt 0 (a i) with h|h
  · have z:=favorable_row a s (angles S) i h;rw [←eq] at z;exact z.trans (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg (α:=ℝ) K)) le_rfl)
  · let f:=fun j=> -a j
    have ff:allowed f:=fun j=>⟨by dsimp [f,a];linarith [(angles S j).2],by dsimp [f,a];linarith [(angles S j).1]⟩
    have neg(j):A (s j) (f i+f j)= -A (s j) (a i+a j):=by dsimp [f];rw [←neg_add,A_odd]
    have z:=favorable_row f s ff i (neg_nonneg.mpr h.le)
    simp_rw [neg,abs_neg] at z;rw [sum_neg_distrib,←eq] at z;apply z.trans;apply add_le_add _ le_rfl;rw [←mul_neg];exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg (α:=ℝ) K)
def levelMarkForce {N:ℕ}(K:ℕ)(U:Finset (Fin N))(w:Point N):ℝ:=(∑i∈U,∑j,|A (rpart w i-rpart w j) (apart w i+apart w j)|)/(levelScaleV K N)
theorem level_mark_force_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(np:0<N)(U:Finset (Fin N)):
    levelMarkForce K U w≤Λ*markMass U+(4/Real.pi)*levelExteriorLoss K w+4*wallSlope*levelMarkExp K U w:=by
  let x:=levelRadialX K w;let r:=rpart w;let u:=levelWidth K N
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have up:0<u:=by dsimp [u,levelWidth];positivity
  have iq(i:Fin N):|x i|≤Λ+(4/Real.pi)*penalty (x i):=by unfold penalty;rw [show 4/Real.pi*(Real.pi/4*max (|x i|-Λ) 0)=max (|x i|-Λ) 0 by field_simp [Real.pi_ne_zero]];linarith [le_max_left (|x i|-Λ) 0]
  have xs:=sum_le_sum (s:=U) (fun i _=>iq i);simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at xs
  have outside:=sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _=>penalty_nonneg (x i))
  have xr:(K:ℝ)*(∑i∈U,|r i|)/((N:ℝ)*(K:ℝ)*u)≤Λ*markMass U+(4/Real.pi)*levelExteriorLoss K w:=by
    have eq:(∑i∈U,|r i|)/u=∑i∈U,|x i|:=by rw [Finset.sum_div];apply sum_congr rfl;intro i _;unfold x levelRadialX;rwa [abs_div,abs_of_pos up]
    have cmp:∑i∈U,|x i|≤(U.card:ℝ)*Λ+(4/Real.pi)*∑i,penalty (x i):=by linarith only [xs,mul_le_mul_of_nonneg_left outside (show 0≤4/Real.pi by positivity)]
    have h:=div_le_div_of_nonneg_right cmp (Nat.cast_nonneg (α:=ℝ) N);rw [←eq] at h
    unfold markMass levelExteriorLoss;change _≤Λ*((U.card:ℝ)/N)+(4/Real.pi)*((∑i,penalty (x i))/N)
    apply le_trans (le_of_eq (by field_simp [kr.ne',up.ne',show (N:ℝ)≠0 by exact_mod_cast np.ne'] <;> ring)) (h.trans_eq (by ring))
  have row:=sum_le_sum (s:=U) (fun i _=>level_force_row_total kp S i)
  simp only [sum_add_distrib,←mul_sum] at row
  have eb:(∑i∈U,∑j,exp (-|r i-r j|))=∑i,∑j,if i∈U then exp (-|r i-r j|) else 0:=by
    have t(i:Fin N):(∑j,if i∈U then exp (-|r i-r j|) else 0)=if i∈U then ∑j,exp (-|r i-r j|) else 0:=by by_cases h:i∈U <;>simp [h]
    simp_rw [t];rw [←sum_filter];simp
  have H:=div_le_div_of_nonneg_right row (show 0≤(N:ℝ)*(K:ℝ)*u by positivity)
  rw [add_div] at H
  rw [mul_div_assoc (4*wallSlope)] at H
  change levelMarkForce K U w≤(K:ℝ)*(∑i∈U,|r i|)/((N:ℝ)*(K:ℝ)*u)+4*wallSlope*((∑i∈U,∑j,exp (-|r i-r j|))/((N:ℝ)*(K:ℝ)*u)) at H
  rw [eb] at H;exact H.trans (add_le_add xr le_rfl)
theorem level_sparse_force_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(U:(N:ℕ)→Finset (Fin N))(van:Tendsto (fun N=>markMass (U N)) atTop (𝓝 0)):
    Tendsto (fun N=>levelMarkForce K (U N) (w N)) atTop (𝓝 0):=by
  apply squeeze_zero' (.of_forall fun N=>div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>abs_nonneg _) (by unfold levelScaleV levelWidth;positivity)) ((eventually_gt_atTop (0:ℕ)).mono (fun N np=>level_mark_force_bound kp (S N) np (U N))) _
  simpa using ((van.const_mul Λ).add ((level_exterior_loss_limit K kp w S).const_mul (4/Real.pi))).add ((level_sparse_exp_limit K kp w S U van).const_mul (4*wallSlope))

#print axioms level_sparse_force_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
