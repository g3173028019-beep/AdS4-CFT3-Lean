import AdS4CFT3.TwistedVacuumChiralClearance
import AdS4CFT3.TwistedVectorSparseLimit
/-! # Both physical logarithmic kernels have vanishing mass on sparse close pairs
This applies to the original undamped chiral and vector nodes, not only
to a smooth test. No microscopic cutoff bound on angles is assumed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Filter RadialBethe
open scoped Topology
def chiralScale:ℝ:=Real.exp 2*(1+Real.pi)
theorem chiralScale_one:1≤chiralScale:=by unfold chiralScale;have h:1≤Real.exp 2:=Real.one_le_exp (by norm_num);nlinarith [mul_nonneg (Real.exp_pos 2).le Real.pi_pos.le]
theorem chord_sq (a s:ℝ):‖node (Real.pi+2*a) (-(2*s))‖^2=(1-exp (-(2*s)))^2+4*exp (-(2*s))*cos a^2:=by
  let θ:=Real.pi+2*a;let q:=exp (-(2*s))
  have hin:cos θ= -(2*cos a^2-1):=by unfold θ;rw [Real.cos_add,Real.cos_pi,Real.sin_pi,Real.cos_two_mul];ring
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,node_re,node_im]
  change (1-q*cos θ)*(1-q*cos θ)+(-q*sin θ)*(-q*sin θ)=(1-q)^2+4*q*cos a^2
  have tr:=Real.sin_sq_add_cos_sq θ
  linear_combination q^2*tr-2*q*hin
theorem true_chiral_chord {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N)(hs:|rpart w i-rpart w j|≤1):
    repulsionE w i j≤chiralScale*‖node (Real.pi+2*(apart w i+apart w j)) (-(2*|rpart w i-rpart w j|))‖:=by
  let s:=|rpart w i-rpart w j|;let a:=apart w i+apart w j;let c:=Real.pi/2-|a|;let q:=exp (-(2*s));let H:=‖node (Real.pi+2*a) (-(2*s))‖
  have sp:0≤s:=abs_nonneg _;have ha:=allowed_pair (angles S) i j
  have cp:0≤c:=sub_nonneg.mpr (abs_lt.mpr ha).le
  have cb:c≤Real.pi/2:=sub_le_self _ (abs_nonneg _)
  have qp:0<q:=exp_pos _;have q1:q≤1:=Real.exp_le_one_iff.mpr (by dsimp [s];linarith [sp])
  have H0:0≤H:=norm_nonneg _
  have cap:0≤cos a:=(Real.cos_pos_of_mem_Ioo ha).le
  have sq:H^2=(1-q)^2+4*q*cos a^2:=chord_sq a s
  have Hr:1-q≤H:=(sq_le_sq₀ (sub_nonneg.mpr q1) H0).mp (by linarith [mul_nonneg qp.le (sq_nonneg (cos a))])
  have Ha:2*q*cos a≤H:=by
    apply (sq_le_sq₀ (by positivity) H0).mp
    have v:=mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr q1)) (sq_nonneg (cos a))
    nlinarith only [sq,v,sq_nonneg (1-q)]
  have trig:c≤Real.pi/2*cos a:=by
    have g:=Real.mul_le_sin cp cb
    have h:sin c=cos a:=by dsimp [c];rw [Real.sin_pi_div_two_sub,Real.cos_abs]
    rw [h] at g;field_simp [Real.pi_ne_zero] at g ⊢;linarith
  have er:q*exp (2*s)=1:=by dsimp [q];rw [←exp_add];simp
  have u:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*s)) qp.le;rw [er] at u
  have b:q*(s+c)≤(1+Real.pi)*H:=by
    nlinarith only [mul_le_mul_of_nonneg_left trig qp.le,mul_le_mul_of_nonneg_left Ha Real.pi_pos.le,sq_nonneg (0:ℝ),Hr,u,mul_nonneg qp.le sp,mul_nonneg Real.pi_pos.le H0]
  have ee:exp (-2)≤q:=exp_le_exp.mpr (by change -(2:ℝ)≤ -(2*s);linarith)
  have leE:repulsionE w i j≤s+c:=by unfold repulsionE;change min 1 (s+Real.pi/2-|a|)≤s+c;unfold c;linarith [min_le_right 1 (s+Real.pi/2-|a|)]
  have z:exp (-2)*repulsionE w i j≤(1+Real.pi)*H:=((mul_le_mul_of_nonneg_left leE (exp_pos _).le).trans (mul_le_mul_of_nonneg_right ee (add_nonneg sp cp))).trans b
  have id:exp 2*exp (-2)=1:=by rw [←exp_add];norm_num
  have F:=mul_le_mul_of_nonneg_left z (exp_pos 2).le;rw [←mul_assoc,id,one_mul] at F;unfold chiralScale;change _≤(exp 2*(1+Real.pi))*H;linarith only [F]
def chiralLogConst:ℝ:=log 2+log chiralScale
theorem chiral_log_cost {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N)(hs:|rpart w i-rpart w j|≤1):
    |shortLog (Real.pi+2*(apart w i+apart w j)) (2*|rpart w i-rpart w j|)|≤chiralLogConst+log (1/repulsionE w i j):=by
  let θ:=Real.pi+2*(apart w i+apart w j);let s:=2*|rpart w i-rpart w j|
  let E:=repulsionE w i j;let H:=‖node θ (-s)‖
  have e0:0<E:=repulsionE_pos S i j
  have q:=true_chiral_chord S i j hs;change E≤chiralScale*H at q
  have cp:0<chiralScale:=zero_lt_one.trans_le chiralScale_one
  have Hp:0<H:=by by_contra! z;linarith only [q,mul_nonpos_of_nonneg_of_nonpos cp.le z,e0]
  have H2:H≤2:=by
    unfold H node
    have z:=norm_sub_le (1:ℂ) ((↑(exp (-s)):ℂ)*phase θ)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,norm_phase,mul_one] at z
    linarith only [z,Real.exp_le_one_iff.mpr (show -s≤0 by dsimp [s];nlinarith [abs_nonneg (rpart w i-rpart w j)])]
  have l:1/H≤chiralScale*(1/E):=by rw [mul_one_div];apply (div_le_div_iff₀ Hp e0).mpr;linarith only [q]
  have t:=Real.log_le_log (one_div_pos.mpr Hp) l
  rw [one_div,Real.log_inv,Real.log_mul cp.ne' (one_div_pos.mpr e0).ne'] at t
  have lo:=repulsion_log_nonneg S i j;change 0≤log (1/E) at lo
  change |log H|≤(log 2+log chiralScale)+log (1/E)
  rw [abs_le];constructor <;>linarith only [t,Real.log_le_log Hp H2,lo,Real.log_nonneg chiralScale_one,Real.log_nonneg (by norm_num : 1≤(2:ℝ))]
def selectedChiralLog {N:ℕ}(w:Point N)(U:Fin N→Finset (Fin N)):ℝ:=∑i,∑j∈U i,|shortLog (Real.pi+2*(apart w i+apart w j)) (2*|rpart w i-rpart w j|)|
theorem sparse_chiral_vector (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(U:(N:ℕ)→Fin N→Finset (Fin N))
    (nd:∀N,∀i,∀j∈U N i,i≠j)(near:∀N,∀i,∀j∈U N i,|rpart (w N) i-rpart (w N) j|≤1)
    (van:Tendsto (fun N=>selectionMass (U N)) atTop (𝓝 0)):
    Tendsto (fun N=>selectedChiralLog (w N) (U N)/scaleV N) atTop (𝓝 0) ∧
    Tendsto (fun N=>selectedVectorLog (w N) (U N)/scaleV N) atTop (𝓝 0):=by
  have clear:=sparse_pair_clearance w S U van
  refine ⟨?_,vector_sparse_limit w S U nd near van clear⟩
  apply squeeze_zero (fun N=>div_nonneg (sum_nonneg (fun i _=>sum_nonneg fun j _=>abs_nonneg _)) (by unfold scaleV;positivity)) _ (show Tendsto (fun N=>chiralLogConst*selectionMass (U N)+selectionClearance (w N) (U N)) atTop (𝓝 0) by simpa using (van.const_mul chiralLogConst).add clear)
  intro N;have H:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=U N i) (fun j h=>chiral_log_cost (S N) i j (near N i j h)))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at H
  have d:=div_le_div_of_nonneg_right H (show 0≤scaleV N by unfold scaleV;positivity)
  change selectedChiralLog (w N) (U N)/scaleV N≤((∑i:Fin N,((U N i).card:ℝ))*chiralLogConst+selectedEdgeLog (w N) (U N))/scaleV N at d
  rw [add_div] at d;apply d.trans_eq;change _=chiralLogConst*((∑i:Fin N,((U N i).card:ℝ))/scaleV N)+selectedEdgeLog (w N) (U N)/scaleV N;ring
#print axioms sparse_chiral_vector
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

