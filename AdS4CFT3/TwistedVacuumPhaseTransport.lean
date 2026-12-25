import AdS4CFT3.TwistedVacuumChiralVectorUI
import AdS4CFT3.TwistedHandleRemoveCutoff
/-! # Transport of actual genuine holonomy phases inside the exponential pair cloud
The physical vector and chiral phases differ from their macroscopic
limits by an error with vanishing exponential two-particle expectation,
including the full angular edge. This is not inferred from one-body
mean-square convergence alone; sparse marked-pair absolute continuity is used. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Filter Real
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
def phaseErr {N:ℕ}(w:Point N)(i:Fin N):ℝ:=|b (radialX w i)-apart w i|
def macroDrift {N:ℕ}(w:Point N)(i j:Fin N):ℝ:=|b (radialX w i)-b (radialX w j)|
def phCost {N:ℕ}(w:Point N)(i j:Fin N):ℝ:=phaseErr w i+phaseErr w j+macroDrift w i j
def phTransport {N:ℕ}(w:Point N):ℝ:=(∑i,∑j,phCost w i j*exp (-|rpart w i-rpart w j|))/scaleV N
def phaseCloud {N:ℕ}(w:Point N):ℝ:=(∑i,∑j,phaseErr w i*exp (-|rpart w i-rpart w j|))/scaleV N
theorem b_lipschitz (x y:ℝ):|b x-b y|≤lineSlope*|x-y|:=by
  let g:=fun z=>z/(2*sqrt 2);let f:=fun z=>min (Real.pi/4) (g z)
  have hi:|f x-f y|≤|g x-g y|:=by simpa only [f,sub_self,abs_zero,max_eq_right (abs_nonneg (g x-g y))] using abs_min_sub_min_le_max (Real.pi/4) (g x) (Real.pi/4) (g y)
  have lo:|b x-b y|≤|f x-f y|:=by change |max (-(Real.pi)/4) (f x)-max (-(Real.pi)/4) (f y)|≤_;simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (f x-f y))] using abs_max_sub_max_le_max (-(Real.pi)/4) (f x) (-(Real.pi)/4) (f y)
  apply (lo.trans hi).trans_eq;unfold g lineSlope;rw [←sub_div,abs_div,abs_of_nonneg (by positivity : 0≤2*sqrt 2)];ring
theorem phase_error_bound {N:ℕ}{w:Point N}(S:State 1 w)(i:Fin N):phaseErr w i≤Real.pi/2:=by
  change |b _-apart w i|≤_;exact (abs_sub ..).trans (by linarith [clipped_bound (radialX w i),abs_lt.mpr (angles S i)])
theorem phaseCloud_cut {N:ℕ}{w:Point N}(S:State 1 w)(np:0<N){e:ℝ}(ep:0<e):
    phaseCloud w≤e*cloudBound 1+(Real.pi/2)*markExp (phaseMarks w e) w:=by
  let U:=phaseMarks w e;let d:=fun i j=>|rpart w i-rpart w j|
  have p(i j:Fin N):phaseErr w i*exp (-d i j)≤e*exp (-d i j)+(Real.pi/2)*(if i∈U then exp (-d i j) else 0):=by
    by_cases h:i∈U
    · rw [if_pos h];linarith only [mul_le_mul_of_nonneg_right (phase_error_bound S i) (exp_pos (-d i j)).le,mul_nonneg ep.le (exp_pos (-d i j)).le]
    · rw [if_neg h,mul_zero,add_zero];apply mul_le_mul_of_nonneg_right _ (exp_pos _).le;by_contra! z;exact h (mem_filter.mpr ⟨mem_univ _,z.le⟩)
  have H:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>p i j))
  simp only [sum_add_distrib,←mul_sum] at H
  have a:=div_le_div_of_nonneg_right H (show 0≤scaleV N by unfold scaleV;positivity)
  have ex:=actual_exp_bound S np (a:=1) (by norm_num);simp only [neg_mul,one_mul] at ex
  rw [add_div,mul_div_assoc,mul_div_assoc] at a
  have eq:phaseCloud w=(∑i,phaseErr w i*(∑j,exp (-d i j)))/scaleV N:=by unfold phaseCloud;simp_rw [mul_sum];rfl
  rw [eq];exact a.trans (add_le_add (mul_le_mul_of_nonneg_left ex ep.le) le_rfl)
theorem phaseCloud_zero (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)):Tendsto (fun N=>phaseCloud (w N)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep
  let c:=|cloudBound 1|+1;have cp:0<c:=by dsimp [c];positivity
  let e:=ε/(4*c);have e0:0<e:=by dsimp [e];positivity
  have e1:e*cloudBound 1≤ε/4:=by have h:=mul_le_mul_of_nonneg_left (show cloudBound 1≤c by dsimp [c];linarith [le_abs_self (cloudBound 1)]) e0.le;apply h.trans_eq;dsimp [e];field_simp [cp.ne'] <;>ring
  have mz:=((sparse_exp_limit w S (fun N=>phaseMarks (w N) e) (phase_marks_vanish w S e0)).const_mul (Real.pi/2)).eventually_lt_const (show Real.pi/2*0<ε/2 by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),mz] with N np m
  have h:=phaseCloud_cut (S N) np e0
  have z:0≤phaseCloud (w N):=div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (abs_nonneg _) (exp_pos _).le) (by unfold scaleV;positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z];linarith
theorem transport_bound {N:ℕ}{w:Point N}(S:State 1 w)(np:0<N):phTransport w≤2*phaseCloud w+(2*lineSlope/Real.sqrt N)*cloudBound (1/2):=by
  let d:=fun i j=>|rpart w i-rpart w j|;let G:=fun i j=>exp (-d i j);let u:=sqrt (N:ℝ)
  have up:0<u:=Real.sqrt_pos.mpr (by exact_mod_cast np)
  have one(i j:Fin N):macroDrift w i j*G i j≤(2*lineSlope/u)*exp (-(1/2)*d i j):=by
    have b:=b_lipschitz (radialX w i) (radialX w j);unfold radialX at b;rw [←sub_div,abs_div,abs_of_pos up] at b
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
  have sec:(∑i,∑j,phaseErr w j*G i j)=(∑i,∑j,phaseErr w i*G i j):=by
    rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;dsimp [G,d];rw [abs_sub_comm (rpart w j) (rpart w i)]
  have H:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>one i j))
  simp only [←mul_sum] at H
  have HH:=div_le_div_of_nonneg_right H (show 0≤scaleV N by unfold scaleV;positivity);rw [mul_div_assoc] at HH
  have q:=HH.trans (mul_le_mul_of_nonneg_left (actual_exp_bound S np (a:=1/2) (by norm_num)) (div_nonneg (mul_nonneg (by norm_num) lineSlope_pos.le) up.le))
  change (∑i,∑j,(phaseErr w i+phaseErr w j+macroDrift w i j)*G i j)/scaleV N≤2*((∑i,∑j,phaseErr w i*G i j)/scaleV N)+_
  simp only [add_mul,sum_add_distrib,add_div,sec]
  linarith only [q]
theorem actual_phase_transport (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)):Tendsto (fun N=>phTransport (w N)) atTop (𝓝 0):=by
  have p:=phaseCloud_zero w S
  have z:Tendsto (fun N:ℕ=>(2*lineSlope/sqrt N)*cloudBound (1/2)) atTop (𝓝 0):=by simpa [scaleN,div_eq_mul_inv] using (((tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul (2*lineSlope)).mul_const (cloudBound (1/2)))
  apply squeeze_zero' (.of_forall fun N=>div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (by unfold phCost phaseErr macroDrift;positivity) (exp_pos _).le) (by unfold scaleV;positivity)) ((eventually_gt_atTop (0:ℕ)).mono (fun N np=>transport_bound (S N) np)) _
  simpa using (p.const_mul 2).add z
theorem angular_replacement {N:ℕ}(w:Point N)(i j:Fin N):
    |vectorAngle w i j-0|≤phCost w i j ∧ |chiralAngle w i j-(Real.pi+4*b (radialX w i))|≤2*phCost w i j:=by
  let A:=apart w;let B:=fun i=>b (radialX w i)
  have e1:|A j-A i|≤|A j-B j|+|B j-B i|+|B i-A i|:=by linarith only [abs_sub_le (A j) (B j) (A i),abs_sub_le (B j) (B i) (A i)]
  have e2:|(A i-B i)+(A j-B j)+(B j-B i)|≤|A i-B i|+|A j-B j|+|B j-B i|:=by exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
  have f:Real.pi+2*(A i+A j)-(Real.pi+4*B i)=2*((A i-B i)+(A j-B j)+(B j-B i)):=by ring
  change |A j-A i-0|≤|B i-A i|+|B j-A j|+|B i-B j| ∧ |Real.pi+2*(A i+A j)-(Real.pi+4*B i)|≤2*(|B i-A i|+|B j-A j|+|B i-B j|)
  rw [sub_zero,f,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  rw [abs_sub_comm (A j) (B j),abs_sub_comm (B j) (B i)] at e1 e2;rw [abs_sub_comm (A i) (B i)] at e2
  constructor <;>linarith
#print axioms actual_phase_transport
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

