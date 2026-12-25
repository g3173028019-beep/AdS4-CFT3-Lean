import AdS4CFT3.TwistedVacuumPhaseLaw
import AdS4CFT3.TwistedVacuumWallCost
/-! # Vanishing mass of arbitrary shrinking true-angular wall layers
The indicators may depend on rank. The estimate retains the uniformly
integrable radial first moment on this subset, not only its probability. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset Set
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def wallMass {N:ℕ}(w:Point N)(h:ℝ):ℝ:=(∑i,if wallMargin w i≤h then (1:ℝ) else 0)/(N:ℝ)
def wallRadiusMass {N:ℕ}(w:Point N)(h:ℝ):ℝ:=(∑i,if wallMargin w i≤h then |radialX w i| else 0)/(N:ℝ)
theorem wallMass_nonneg {N:ℕ}(w:Point N)(h:ℝ):0≤wallMass w h:=by unfold wallMass;apply div_nonneg _ (by positivity);apply sum_nonneg;intro i _;split_ifs <;>positivity
theorem wallRadiusMass_nonneg {N:ℕ}(w:Point N)(h:ℝ):0≤wallRadiusMass w h:=by unfold wallRadiusMass;apply div_nonneg _ (by positivity);apply sum_nonneg;intro i _;split_ifs <;>positivity
theorem wall_probability_bound {N:ℕ}(w:Point N)(hN:0<N)(n:ℕ){h:ℝ}(hh:h≤lineSlope*(Λ-coreRadius n)/2):
    wallMass w h≤1-radialAverage w (coreMask n)+fullAngleError w/(lineSlope*(Λ-coreRadius n)/2)^2:=by
  let R:=coreRadius n;let η:=lineSlope*(Λ-R)/2;let x:=radialX w;let a:=apart w
  have rr:R<Λ:=by dsimp [R,coreRadius];linarith [show 0<1/((n:ℝ)+1) by positivity]
  have ep:0<η:=div_pos (mul_pos lineSlope_pos (sub_pos.mpr rr)) (by norm_num)
  have k(i:Fin N):(if wallMargin w i≤h then (1:ℝ) else 0)≤1-coreMask n (x i)+(b (x i)-a i)^2/η^2:=by
    have pos:0≤1-coreMask n (x i):=sub_nonneg.mpr (coreMask_unit _ _).2
    split_ifs with bad
    · by_cases hx:|x i|≤R
      · obtain ⟨l,r⟩:=abs_le.mp (hx.trans rr.le)
        have z:|b (x i)|≤lineSlope*R:=by
          rw [b_inside l r,show x i/(2*Real.sqrt 2)=lineSlope*x i by unfold lineSlope;ring,abs_mul,abs_of_pos lineSlope_pos]
          exact mul_le_mul_of_nonneg_left hx lineSlope_pos.le
        have t:=abs_sub_abs_le_abs_sub (a i) (b (x i))
        have e1:η≤|b (x i)-a i|:=by
          change Real.pi/4-|a i|≤h at bad;change h≤η at hh
          rw [abs_sub_comm] at t;have eq:=edge_angle
          dsimp [η] at hh ⊢;nlinarith only [z,t,bad,hh,eq]
        have sq:η^2≤(b (x i)-a i)^2:=by simpa [sq_abs] using sq_le_sq₀ ep.le (abs_nonneg _) |>.2 e1
        have P:1≤(b (x i)-a i)^2/η^2:=(le_div_iff₀ (sq_pos_of_pos ep)).mpr (by simpa using sq);linarith
      · rw [coreMask_zero n (le_of_not_ge hx),sub_zero];linarith [div_nonneg (sq_nonneg (b (x i)-a i)) (sq_nonneg η)]
    · exact add_nonneg pos (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have sum:=sum_le_sum (s:=univ) (fun i _=>k i)
  simp only [sum_add_distrib,sum_sub_distrib,←sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at sum
  have np:0<(N:ℝ):=by exact_mod_cast hN
  unfold wallMass radialAverage fullAngleError
  apply (div_le_iff₀ np).2;apply sum.trans_eq
  change _=(1-_/(N:ℝ)+(_/(N:ℝ))/η^2)*(N:ℝ)
  field_simp [np.ne',ep.ne'] <;>ring
theorem shrinking_wall_mass (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(h:ℕ→ℝ)(hz:Tendsto h atTop (𝓝 0)):
    Tendsto (fun N=>wallMass (w N) (h N)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep
  have hp:0<ε/4:=by positivity
  have cu:Tendsto (fun n=>1-uniformAverage (coreMask n)) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub core_integral
  obtain ⟨n,cheap⟩:=(cu.eventually_lt_const hp).exists
  let e:=lineSlope*(Λ-coreRadius n)/2
  have rr:coreRadius n<Λ:=by unfold coreRadius;linarith [show 0<1/((n:ℝ)+1) by positivity]
  have e0:0<e:=div_pos (mul_pos lineSlope_pos (sub_pos.mpr rr)) (by norm_num)
  have ext:=bounded_test_limit w S (coreMask n) (coreMask_cont n) (B:=1) (fun x=>by rw [abs_of_nonneg (coreMask_unit _ _).1];exact (coreMask_unit n x).2)
  have sz:Tendsto (fun N=>fullAngleError (w N)/e^2) atTop (𝓝 0):=by simpa using (actual_angular_profile w S).div_const (e^2)
  have out:=((tendsto_const_nhds (x:=(1:ℝ))).sub ext).eventually_lt_const (by linarith [cheap]:1-uniformAverage (coreMask n)<ε/2)
  filter_upwards [eventually_gt_atTop (0:ℕ),hz.eventually_lt_const e0,sz.eventually_lt_const hp,out] with N np he ha hb
  have v:=wall_probability_bound (w N) np n he.le
  change _≤1-radialAverage (w N) (coreMask n)+fullAngleError (w N)/e^2 at v
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (wallMass_nonneg _ _)];linarith
theorem wall_radius_bound {N:ℕ}(w:Point N)(h:ℝ):wallRadiusMass w h≤Λ*wallMass w h+(4/Real.pi)*exteriorLoss w:=by
  let x:=radialX w
  have pt(i:Fin N):(if wallMargin w i≤h then |x i| else 0)≤Λ*(if wallMargin w i≤h then (1:ℝ) else 0)+(4/Real.pi)*penalty (x i):=by
    split_ifs
    · rw [mul_one,penalty,show 4/Real.pi*(Real.pi/4*max (|x i|-Λ) 0)=max (|x i|-Λ) 0 by field_simp [Real.pi_ne_zero]];linarith [le_max_left (|x i|-Λ) 0]
    · rw [mul_zero,zero_add];exact mul_nonneg (by positivity) (penalty_nonneg _)
  have sum:=sum_le_sum (s:=univ) (fun i _=>pt i);simp only [sum_add_distrib,←mul_sum] at sum
  have zz:=div_le_div_of_nonneg_right sum (Nat.cast_nonneg (α:=ℝ) N)
  unfold wallRadiusMass wallMass exteriorLoss
  apply zz.trans_eq;ring
theorem shrinking_wall_radial_mass (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(h:ℕ→ℝ)(hz:Tendsto h atTop (𝓝 0)):
    Tendsto (fun N=>wallRadiusMass (w N) (h N)) atTop (𝓝 0):=by
  apply squeeze_zero (fun N=>wallRadiusMass_nonneg _ _) (fun N=>wall_radius_bound _ _) _
  simpa using ((shrinking_wall_mass w S h hz).const_mul Λ).add ((actual_exterior_loss_limit w S).const_mul (4/Real.pi))
#print axioms shrinking_wall_radial_mass
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

