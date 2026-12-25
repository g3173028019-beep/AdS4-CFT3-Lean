import AdS4CFT3.TwistedGeneralLevelLaplace
import AdS4CFT3.TwistedVacuumPhaseTransport
/-! Actual angular replacement inside the exponentially damped pair
cloud at each fixed positive level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Filter Real
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
def levelPhaseErr {N:ℕ}(K:ℕ)(w:Point N)(i:Fin N):ℝ:=|b (levelRadialX K w i)-apart w i|
def levelMacroDrift {N:ℕ}(K:ℕ)(w:Point N)(i j:Fin N):ℝ:=|b (levelRadialX K w i)-b (levelRadialX K w j)|
def levelPhCost {N:ℕ}(K:ℕ)(w:Point N)(i j:Fin N):ℝ:=levelPhaseErr K w i+levelPhaseErr K w j+levelMacroDrift K w i j
def levelPhTransport {N:ℕ}(K:ℕ)(w:Point N):ℝ:=(∑i,∑j,levelPhCost K w i j*exp (-|rpart w i-rpart w j|))/levelScaleV K N
def levelPhaseCloud {N:ℕ}(K:ℕ)(w:Point N):ℝ:=(∑i,∑j,levelPhaseErr K w i*exp (-|rpart w i-rpart w j|))/levelScaleV K N
theorem level_phase_error_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i:Fin N):levelPhaseErr K w i≤Real.pi/2:=by
  change |b _-apart w i|≤_;exact (abs_sub ..).trans (by linarith [clipped_bound (levelRadialX K w i),abs_lt.mpr (angles S i)])
theorem level_phaseCloud_cut {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(np:0<N){e:ℝ}(ep:0<e):
    levelPhaseCloud K w≤e*levelCloudBound K 1+(Real.pi/2)*levelMarkExp K (levelPhaseMarks K w e) w:=by
  let U:=levelPhaseMarks K w e;let d:=fun i j=>|rpart w i-rpart w j|
  have p(i j:Fin N):levelPhaseErr K w i*exp (-d i j)≤e*exp (-d i j)+(Real.pi/2)*(if i∈U then exp (-d i j) else 0):=by
    by_cases h:i∈U
    · rw [if_pos h];linarith only [mul_le_mul_of_nonneg_right (level_phase_error_bound kp S i) (exp_pos (-d i j)).le,mul_nonneg ep.le (exp_pos (-d i j)).le]
    · rw [if_neg h,mul_zero,add_zero];apply mul_le_mul_of_nonneg_right _ (exp_pos _).le;by_contra! z;exact h (mem_filter.mpr ⟨mem_univ _,z.le⟩)
  have H:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>p i j))
  simp only [sum_add_distrib,←mul_sum] at H
  have a:=div_le_div_of_nonneg_right H (show 0≤levelScaleV K N by unfold levelScaleV levelWidth;positivity)
  have ex:=level_actual_exp_bound kp S np (a:=1) (by norm_num);simp only [neg_mul,one_mul] at ex
  rw [add_div,mul_div_assoc,mul_div_assoc] at a
  have eq:levelPhaseCloud K w=(∑i,levelPhaseErr K w i*(∑j,exp (-d i j)))/levelScaleV K N:=by unfold levelPhaseCloud;simp_rw [mul_sum];rfl
  rw [eq];exact a.trans (add_le_add (mul_le_mul_of_nonneg_left ex ep.le) le_rfl)
theorem level_phaseCloud_zero (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):Tendsto (fun N=>levelPhaseCloud K (w N)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep
  let c:=|levelCloudBound K 1|+1;have cp:0<c:=by dsimp [c];positivity
  let e:=ε/(4*c);have e0:0<e:=by dsimp [e];positivity
  have e1:e*levelCloudBound K 1≤ε/4:=by have h:=mul_le_mul_of_nonneg_left (show levelCloudBound K 1≤c by dsimp [c];linarith [le_abs_self (levelCloudBound K 1)]) e0.le;apply h.trans_eq;dsimp [e];field_simp [cp.ne'] <;>ring
  have mz:=((level_sparse_exp_limit K kp w S (fun N=>levelPhaseMarks K (w N) e) (level_phase_marks_vanish K kp w S e0)).const_mul (Real.pi/2)).eventually_lt_const (show Real.pi/2*0<ε/2 by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),mz] with N np m
  have h:=level_phaseCloud_cut kp (S N) np e0
  have z:0≤levelPhaseCloud K (w N):=div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (abs_nonneg _) (exp_pos _).le) (by unfold levelScaleV levelWidth;positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z];linarith
theorem level_transport_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(np:0<N):levelPhTransport K w≤2*levelPhaseCloud K w+(2*lineSlope/levelWidth K N)*levelCloudBound K (1/2):=by
  let d:=fun i j=>|rpart w i-rpart w j|;let G:=fun i j=>exp (-d i j);let u:=levelWidth K N
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have up:0<u:=by dsimp [u,levelWidth];positivity
  have one(i j:Fin N):levelMacroDrift K w i j*G i j≤(2*lineSlope/u)*exp (-(1/2)*d i j):=by
    have b:=b_lipschitz (levelRadialX K w i) (levelRadialX K w j);unfold levelRadialX at b;rw [←sub_div,abs_div,abs_of_pos up] at b
    have a:=mul_le_mul_of_nonneg_right b (exp_pos (-d i j)).le
    have v:d i j*G i j≤2*exp (-(1/2)*d i j):=by
      have z:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (d i j/2)) (exp_pos (-d i j)).le
      rw [←exp_add,show d i j/2+-d i j= -(1/2)*d i j by ring] at z
      dsimp [G];nlinarith only [z,(exp_pos (-d i j)).le]
    calc
      _≤lineSlope*(d i j/u)*G i j:=a
      _=(lineSlope/u)*(d i j*G i j):=by ring
      _≤(lineSlope/u)*(2*exp (-(1/2)*d i j)):=mul_le_mul_of_nonneg_left v (div_nonneg lineSlope_pos.le up.le)
      _=_:=by ring
  have sec:(∑i,∑j,levelPhaseErr K w j*G i j)=(∑i,∑j,levelPhaseErr K w i*G i j):=by
    rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;dsimp [G,d];rw [abs_sub_comm (rpart w j) (rpart w i)]
  have H:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>one i j))
  simp only [←mul_sum] at H
  have HH:=div_le_div_of_nonneg_right H (show 0≤levelScaleV K N by unfold levelScaleV levelWidth;positivity);rw [mul_div_assoc] at HH
  have q:=HH.trans (mul_le_mul_of_nonneg_left (level_actual_exp_bound kp S np (a:=1/2) (by norm_num)) (div_nonneg (mul_nonneg (by norm_num) lineSlope_pos.le) up.le))
  change (∑i,∑j,(levelPhaseErr K w i+levelPhaseErr K w j+levelMacroDrift K w i j)*G i j)/levelScaleV K N≤2*((∑i,∑j,levelPhaseErr K w i*G i j)/levelScaleV K N)+_
  simp only [add_mul,sum_add_distrib,add_div,sec]
  linarith only [q]
theorem level_actual_phase_transport (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):Tendsto (fun N=>levelPhTransport K (w N)) atTop (𝓝 0):=by
  have p:=level_phaseCloud_zero K kp w S
  have z:Tendsto (fun N:ℕ=>(2*lineSlope/levelWidth K N)*levelCloudBound K (1/2)) atTop (𝓝 0):=by
    have l:=(((tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul (2*lineSlope*sqrt (K:ℝ))).mul_const (levelCloudBound K (1/2)))
    simp only [mul_zero,zero_mul] at l
    apply l.congr;intro N;unfold levelWidth scaleN;rw [div_div_eq_mul_div,div_eq_mul_inv] <;> ring
  apply squeeze_zero' (.of_forall fun N=>div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (by unfold levelPhCost levelPhaseErr levelMacroDrift;positivity) (exp_pos _).le) (by unfold levelScaleV levelWidth;positivity)) ((eventually_gt_atTop (0:ℕ)).mono (fun N np=>level_transport_bound kp (S N) np)) _
  simpa using (p.const_mul 2).add z
theorem level_angular_replacement {N:ℕ}(K:ℕ)(w:Point N)(i j:Fin N):
    |vectorAngle w i j-0|≤levelPhCost K w i j ∧ |chiralAngle w i j-(Real.pi+4*b (levelRadialX K w i))|≤2*levelPhCost K w i j:=by
  let A:=apart w;let B:=fun i=>b (levelRadialX K w i)
  have e1:|A j-A i|≤|A j-B j|+|B j-B i|+|B i-A i|:=by linarith only [abs_sub_le (A j) (B j) (A i),abs_sub_le (B j) (B i) (A i)]
  have e2:|(A i-B i)+(A j-B j)+(B j-B i)|≤|A i-B i|+|A j-B j|+|B j-B i|:=by exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
  have f:Real.pi+2*(A i+A j)-(Real.pi+4*B i)=2*((A i-B i)+(A j-B j)+(B j-B i)):=by ring
  change |A j-A i-0|≤|B i-A i|+|B j-A j|+|B i-B j| ∧ |Real.pi+2*(A i+A j)-(Real.pi+4*B i)|≤2*(|B i-A i|+|B j-A j|+|B i-B j|)
  rw [sub_zero,f,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  rw [abs_sub_comm (A j) (B j),abs_sub_comm (B j) (B i)] at e1 e2;rw [abs_sub_comm (A i) (B i)] at e2
  constructor <;>linarith

#print axioms level_actual_phase_transport
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
