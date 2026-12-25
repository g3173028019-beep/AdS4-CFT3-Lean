import AdS4CFT3.TwistedVacuumChiralForce
/-! # Uniform integrability of the true chiral clearance on arbitrary pair sets
The secant clearance E is bounded below by the physical chiral denominator
up to a fixed factor. When E is small the first endpoint is itself
near a true angular wall. Its entire row of absolute forces is already
controlled. No extra assumption on pair outliers is made. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
def chiralC:ℝ:=exp 1+1
theorem chiralC_one:1≤chiralC:=by unfold chiralC;linarith [exp_pos (1:ℝ)]
theorem A_abs {s a:ℝ}(ha:angle a):A s |a|=|A s a|:=by
  by_cases h:0≤a
  · rw [abs_of_nonneg h,abs_of_nonneg (A_nonnegative ha h)]
  · have he:angle (-a):=by constructor <;>linarith [ha.1,ha.2]
    have z:=A_nonnegative (s:=s) he (by linarith);rw [A_odd] at z
    rw [abs_of_neg (lt_of_not_ge h),A_odd,abs_of_nonpos (by linarith)]
theorem short_den_force {s a:ℝ}(s0:0≤s)(s1:s≤1)(ha:angle a):
    log (1/(s+(Real.pi/2-|a|)))≤log chiralC+|A s a|:=by
  let c:=Real.pi/2-|a|
  have av:|a|<Real.pi/2:=abs_lt.mpr ha
  have cp:0<c:=sub_pos.mpr av;have d0:0<s+c:=by linarith
  have ah:angle |a|:=⟨by linarith [abs_nonneg a,Real.pi_pos],av⟩
  obtain ⟨np,dp⟩:=A_factors_pos s ah
  have x:c=Real.pi/2-|a|:=rfl
  have si:0≤sin |a|:=Real.sin_nonneg_of_mem_Icc ⟨abs_nonneg _,by linarith [Real.pi_pos]⟩
  have eq:cos c=sin |a|:=Real.cos_pi_div_two_sub _
  have tri:1-sin |a|≤c:=by have h:=Real.abs_cos_sub_cos_le 0 c;rw [cos_zero,zero_sub,abs_neg,abs_of_pos cp,eq] at h;exact (le_abs_self _).trans h
  have cs:cosh s≤exp s:=by rw [Real.cosh_eq];linarith [Real.exp_le_exp.mpr (show -s≤s by linarith)]
  have sec:exp s-1≤exp 1*s:=by
    have b:=Real.add_one_le_exp (-s)
    have rhs:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr s1) s0
    have q:=mul_le_mul_of_nonneg_left b (exp_pos s).le
    rw [←Real.exp_add,add_neg_cancel,exp_zero] at q
    nlinarith only [q,rhs]
  have cc:cosh s-sin |a|≤chiralC*(s+c):=by unfold chiralC;nlinarith only [cs,sec,tri,mul_nonneg (exp_pos (1:ℝ)).le cp.le,s0]
  have nn:1≤cosh s+sin |a|:=by linarith [one_le_cosh s]
  have wp:0<chiralC:=lt_of_lt_of_le zero_lt_one chiralC_one
  have h:1/(s+c)≤chiralC*((cosh s+sin |a|)/(cosh s-sin |a|)):=by
    rw [←mul_div_assoc];apply (div_le_div_iff₀ d0 dp).mpr
    have g:=mul_le_mul_of_nonneg_left nn (mul_pos wp d0).le;nlinarith only [g,cc]
  have E:=log_le_log (one_div_pos.mpr d0) h
  rw [Real.log_mul wp.ne' (div_pos np dp).ne'] at E
  change _≤log chiralC+A s |a| at E;rw [A_abs ha] at E;exact E
def wallRows {N:ℕ}(w:Point N)(h:ℝ):Finset (Fin N):=univ.filter (fun i=>wallMargin w i≤h)
theorem wall_row_mass {N:ℕ}(w:Point N)(h:ℝ):markMass (wallRows w h)=wallMass w h:=by
  unfold markMass wallRows wallMass;rw [sum_boole]
theorem repulsion_log_nonneg {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):0≤log (1/repulsionE w i j):=log_nonneg ((le_div_iff₀ (repulsionE_pos S i j)).mpr (by rw [one_mul];exact min_le_left ..))
theorem pair_clearance_est {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N){h:ℝ}(hp:0<h)(hh:h≤1):
    log (1/repulsionE w i j)≤log chiralC+1/h+(if i∈wallRows w h then |A (rpart w i-rpart w j) (apart w i+apart w j)| else 0):=by
  let s:=|rpart w i-rpart w j|;let a:=apart w i+apart w j
  have ep:=repulsionE_pos S i j;have sp:0≤s:=abs_nonneg _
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
def selectionMass {N:ℕ}(U:Fin N→Finset (Fin N)):ℝ:=(∑i:Fin N,((U i).card:ℝ))/((N:ℝ)*sqrt N)
def selectionClearance {N:ℕ}(w:Point N)(U:Fin N→Finset (Fin N)):ℝ:=(∑i:Fin N,∑j∈U i,log (1/repulsionE w i j))/((N:ℝ)*sqrt N)
theorem clearance_cut {N:ℕ}{w:Point N}(S:State 1 w)(U:Fin N→Finset (Fin N)){h:ℝ}(hp:0<h)(hh:h≤1):
    selectionClearance w U≤(log chiralC+1/h)*selectionMass U+markForce (wallRows w h) w:=by
  let V:=wallRows w h;let B:=log chiralC+1/h;let Q:=fun i j=>|A (rpart w i-rpart w j) (apart w i+apart w j)|
  have inner(i:Fin N):(∑j∈U i,log (1/repulsionE w i j))≤B*((U i).card:ℝ)+(if i∈V then ∑j,Q i j else 0):=by
    have f:=sum_le_sum (s:=U i) (fun j _=>pair_clearance_est S i j hp hh)
    change _≤∑j∈U i,(B+if i∈V then Q i j else 0) at f;rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ B] at f
    by_cases k:i∈V
    · simp only [k,ite_true] at f ⊢;exact f.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>abs_nonneg _)))
    · simpa [k] using f
  have H:=sum_le_sum (s:=univ) (fun i _=>inner i);rw [sum_add_distrib,←mul_sum,←sum_filter] at H
  simp only [filter_mem_eq_inter,univ_inter] at H
  have D:=div_le_div_of_nonneg_right H (show 0≤(N:ℝ)*sqrt N by positivity)
  rw [add_div,mul_div_assoc] at D;exact D
theorem sparse_pair_clearance (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(U:(N:ℕ)→Fin N→Finset (Fin N))
    (van:Tendsto (fun N=>selectionMass (U N)) atTop (𝓝 0)):
    Tendsto (fun N=>selectionClearance (w N) (U N)) atTop (𝓝 0):=by
  let p:=fun N=>selectionMass (U N)
  have p0(N):0≤p N:=div_nonneg (sum_nonneg fun i _=>Nat.cast_nonneg _) (by positivity)
  let h:=fun N:ℕ=>sqrt (p N+1/((N:ℝ)+1))
  have hp(N):0<h N:=Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (p0 N) (by positivity))
  have fl:Tendsto (fun N:ℕ=>1/((N:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hz:Tendsto h atTop (𝓝 0):=by simpa [h,p] using (van.add fl).sqrt
  have wall:Tendsto (fun N=>markMass (wallRows (w N) (h N))) atTop (𝓝 0):=by simpa only [wall_row_mass] using shrinking_wall_mass w S h hz
  have f:=sparse_force_limit w S (fun N=>wallRows (w N) (h N)) wall
  have z(N):0≤selectionClearance (w N) (U N):=div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>repulsion_log_nonneg (S N) i j) (by positivity)
  apply squeeze_zero' (.of_forall z) _ (show Tendsto (fun N=>(log chiralC)*p N+h N+markForce (wallRows (w N) (h N)) (w N)) atTop (𝓝 0) by simpa using ((van.const_mul (log chiralC)).add hz).add f)
  filter_upwards [hz.eventually_lt_const zero_lt_one] with N one
  have c:=clearance_cut (S N) (U N) (hp N) one.le
  have hs:(h N)^2=p N+1/((N:ℝ)+1):=Real.sq_sqrt (add_nonneg (p0 N) (by positivity))
  have pp:p N/h N≤h N:=(div_le_iff₀ (hp N)).mpr (by nlinarith [show 0≤1/((N:ℝ)+1) by positivity])
  change selectionClearance (w N) (U N)≤(log chiralC+1/h N)*p N+_ at c
  linarith only [c,show (1/h N)*p N≤h N by convert pp using 1 <;>ring]
#print axioms sparse_pair_clearance
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

