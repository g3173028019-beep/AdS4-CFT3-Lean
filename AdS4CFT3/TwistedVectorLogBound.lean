import AdS4CFT3.TwistedVectorRepulsion
import AdS4CFT3.TwistedVectorEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Uniform control of the logarithmic vector pole by the chiral
edge clearance and the exact repulsive Bethe secant. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Real Finset Set RadialBethe Filter
open scoped Topology
def nodeC:ℝ:=Real.exp 1*(1+Real.pi/2)
def vectorConst:ℝ:=Real.log 2+Real.log (repulsionC*nodeC)

theorem node_radial_lower (θ s:ℝ)(hs:0≤s)(h1:s≤1):
    s≤Real.exp 1*‖node θ (-s)‖:=by
  have er:Real.exp (-s)≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have E:Real.exp (-s)*Real.exp s=1:=by rw [←Real.exp_add];simp
  have hr:Real.exp (-s)*s≤1-Real.exp (-s):=by
    have :=mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) (Real.exp_pos (-s)).le
    rw [E] at this;linarith
  have hn:1-Real.exp (-s)≤‖node θ (-s)‖:=by
    calc
      _≤(node θ (-s)).re:=by rw [node_re];nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (Real.exp_pos (-s)).le]
      _≤‖node θ (-s)‖:=Complex.re_le_norm _
  have e1:Real.exp (-1)≤Real.exp (-s):=Real.exp_le_exp.mpr (by linarith)
  have H: Real.exp (-1)*s≤‖node θ (-s)‖:=
    (mul_le_mul_of_nonneg_right e1 hs).trans (hr.trans hn)
  have ep:Real.exp (-1)*Real.exp 1=1:=by rw [←Real.exp_add];norm_num
  have :=mul_le_mul_of_nonneg_right H (Real.exp_pos 1).le
  nlinarith only [this,show Real.exp (-1)*s*Real.exp 1=s by rw [mul_right_comm,ep,one_mul]]

theorem node_angle_lower (θ s:ℝ)(hs:0≤s)(h1:s≤1)(hθ:|θ|≤Real.pi/2):
    |θ|≤(Real.exp 1*(Real.pi/2))*‖node θ (-s)‖:=by
  have hp:0<Real.pi:=Real.pi_pos
  have hsin:2/Real.pi*|θ|≤|Real.sin θ|:=by
    have H:=Real.mul_le_sin (abs_nonneg θ) hθ
    by_cases h:0≤θ
    · rw [abs_of_nonneg h] at H ⊢
      exact H.trans (le_abs_self _)
    · rw [abs_of_nonpos (le_of_not_ge h)] at H ⊢
      rw [Real.sin_neg] at H
      exact H.trans (neg_le_abs _)
  have hn:Real.exp (-s)*|Real.sin θ|≤‖node θ (-s)‖:=by
    calc
      _=|(node θ (-s)).im|:=by rw [node_im,neg_mul,abs_neg,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
      _≤_:=Complex.abs_im_le_norm _
  have ex:Real.exp (-1)≤Real.exp (-s):=Real.exp_le_exp.mpr (by linarith)
  have h:Real.exp (-1)*(2/Real.pi*|θ|)≤‖node θ (-s)‖:=
    (mul_le_mul ex hsin (by positivity) (Real.exp_pos _).le).trans hn
  have ep:Real.exp (-1)*Real.exp 1=1:=by rw [←Real.exp_add];norm_num
  have H:=mul_le_mul_of_nonneg_right h (show 0≤Real.exp 1*(Real.pi/2) by positivity)
  have eq:Real.exp (-1)*(2/Real.pi*|θ|)*(Real.exp 1*(Real.pi/2))=|θ|:=by
    calc
      _=Real.exp (-1)*Real.exp 1*(2/Real.pi*(Real.pi/2))*|θ|:=by ring
      _=_:=by rw [ep];field_simp [hp.ne']
  rw [eq] at H
  exact H.trans_eq (mul_comm _ _)

theorem true_vector_node_comparison {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N)
    (hs:|rpart w i-rpart w j|≤1):
    ‖w (low i)-w (low j)‖≤nodeC*
      ‖node (apart w j-apart w i) (-|rpart w i-rpart w j|)‖:=by
  let s:=|rpart w i-rpart w j|
  let θ:=apart w j-apart w i
  let q:=‖node θ (-s)‖
  have ha:=abs_lt.mpr (angles S i);have hb:=abs_lt.mpr (angles S j)
  have hθ:|θ|≤Real.pi/2:=by unfold θ;linarith [abs_sub (apart w j) (apart w i)]
  have H:=Complex.norm_le_abs_re_add_abs_im (w (low i)-w (low j))
  have EQ: |(w (low i)-w (low j)).re|+|(w (low i)-w (low j)).im|=s+|θ|:=by
    unfold s θ rpart apart
    rw [Complex.sub_re,Complex.sub_im,abs_sub_comm (w (low i)).im (w (low j)).im]
    congr 2
    ring
  rw [EQ] at H
  have hr:=node_radial_lower θ s (by unfold s;positivity) hs
  have hA:=node_angle_lower θ s (by unfold s;positivity) hs hθ
  unfold nodeC
  calc
    _≤_:=H.trans (add_le_add hr hA)
    _=_:=by unfold θ s;ring

theorem localCrowd_pos {N:ℕ}(w:Point N)(i:Fin N):0<localCrowd w i:=by unfold localCrowd;positivity

theorem vectorConst_nonneg:0≤vectorConst:=by
  unfold vectorConst repulsionC nodeC
  have hp:1≤Real.pi:=by linarith [Real.pi_gt_three]
  have he:1≤Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
  apply add_nonneg (Real.log_nonneg (by norm_num))
  apply Real.log_nonneg
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr he),Real.pi_pos]

theorem vector_log_cost {N:ℕ}{w:Point N}(S:State 1 w){i j:Fin N}(hne:i≠j)
    (hs:|rpart w i-rpart w j|≤1):
    |shortLog (apart w j-apart w i) (|rpart w i-rpart w j|)| ≤ 
      vectorConst+Real.log (1/repulsionE w i j)+
      Real.log (1+localCrowd w i/|(i:ℝ)-(j:ℝ)|) := by
  let E:=repulsionE w i j
  let gap:=|(i:ℝ)-(j:ℝ)|
  let D:=localCrowd w i
  let q:=‖node (apart w j-apart w i) (-|rpart w i-rpart w j|)‖
  let A:=repulsionC*nodeC
  have ep:0<E:=repulsionE_pos S i j
  have e1:E≤1:=min_le_left ..
  have gp:0<gap:=by apply abs_pos.mpr;intro h;apply hne;apply Fin.ext;exact_mod_cast sub_eq_zero.mp h
  have dp:0<D:=localCrowd_pos w i
  have ap:0<A:=by unfold A repulsionC nodeC;positivity
  have A1:1≤A:=by
    unfold A repulsionC nodeC
    have hp:1≤Real.pi:=by linarith [Real.pi_gt_three]
    have he:1≤Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      _≤(8*Real.pi*Real.exp 1):=by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr he)]
      _≤_:=le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr he) Real.pi_pos.le])
  have qpos:0<q:=by
    apply norm_pos_iff.mpr
    apply node_nonzero_radial
    intro h
    have eq:rpart w i=rpart w j:=sub_eq_zero.mp (abs_eq_zero.mp (neg_eq_zero.mp h))
    exact hne ((strict_radial_order S).injective eq)
  have q2:q≤2:=by
    unfold q node
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_real,norm_phase,mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (rpart w i-rpart w j)))]
  have hrep:=vector_repulsion S hne hs
  have comp:=true_vector_node_comparison S i j hs
  have H:E≤A*q*(1+D/gap):=by
    apply hrep.trans
    have H0:=mul_le_mul_of_nonneg_left comp (show 0≤repulsionC by unfold repulsionC;positivity)
    have H1:=mul_le_mul_of_nonneg_right H0 (add_nonneg zero_le_one (div_nonneg dp.le gp.le))
    unfold A
    convert H1 using 1 <;>ring
  have F:1/q≤A*(1/E)*(1+D/gap):=by
    apply (div_le_iff₀ qpos).mpr
    have h : 1 ≤ A*q*(1+D/gap)/E := (le_div_iff₀ ep).mpr (by simpa using H)
    calc
      _≤A*q*(1+D/gap)/E:=by exact h
      _=_:=by ring
  have L:=Real.log_le_log (one_div_pos.mpr qpos) F
  rw [one_div,Real.log_inv,Real.log_mul (by positivity) (by positivity),
    Real.log_mul ap.ne' (by positivity)] at L
  have lu:=Real.log_le_log qpos q2
  have le0:0≤Real.log (1/E):=Real.log_nonneg ((le_div_iff₀ ep).mpr (by simpa using e1))
  have ld0:0≤Real.log (1+D/gap):=Real.log_nonneg (le_add_of_nonneg_right (div_nonneg dp.le gp.le))
  have la0:0≤Real.log A:=Real.log_nonneg A1
  have l20:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  unfold shortLog
  change |Real.log q|≤_
  change _≤Real.log 2+Real.log A+Real.log (1/E)+Real.log (1+D/gap)
  apply abs_le.mpr
  constructor <;>linarith

#print axioms vector_log_cost
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
