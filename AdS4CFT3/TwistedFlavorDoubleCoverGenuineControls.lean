import AdS4CFT3.TwistedFlavorDoubleCoverRateEnvelope
import AdS4CFT3.TwistedFlavorUnconditionalRadialRate
/-! # The three covering-estimate inputs come from the genuine microscopic equations
No radial minimum spacing is assumed. CP44 gives a quasipolynomial
off-site *joint* clearance, not a uniform radial lattice. The pure
imaginary diagonal score identifies the exact pole budget on the
reduced physical root. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Real Finset Filter Abelian Physical FourPotential Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology Matrix
private theorem pure_negative_axis {z:ℂ}(star:starRingEnd ℂ z= -z)(dip:0< -z.im):
    ‖z‖= -z.im:=by
  have e:=congrArg Complex.re star
  simp only [Complex.conj_re,Complex.neg_re] at e
  have re:z.re=0:=by linarith only [e]
  have sq:=Complex.norm_mul_self_eq_normSq z
  rw [Complex.normSq_apply,re,zero_mul,zero_add] at sq
  nlinarith only [sq,norm_nonneg z,dip]

theorem canonical_score_controls {k:ℕ}(hk:0<k){p:Region}{η:ℝ}
    (ha:0<p.α)(hb:0<p.β)(hη:Independent.allowed p η)
    (w:(n:ℕ)→Point n)(S:∀n,State p (levelTime k hk) η (w n)):
    let G:=fun n (i j:Fin n)=>coeff p (dif (w n) i j)
    ∃(c:ℝ)(L:ℕ→ℝ),0<c ∧ (∀n,0≤L n) ∧ (∀n i,c≤‖G n i i‖) ∧
      (∀n i j,i≠j→‖G n i j‖≤L n) ∧ (∀n,(jMatrix (k:ℂ) (G n)).det≠0) ∧
      Tendsto (fun n:ℕ=>Real.log (1+L n)/Real.sqrt n) atTop (𝓝 0) ∧
      Tendsto (fun n:ℕ=>Real.log (detBudget k (G n))/rankScale n) atTop (𝓝 0):=by
  intro G
  obtain ⟨U,A,up,u1,A1,lower⟩:=genuine_joint_clearance_bound ha hb hk
  let δ:=fun n=>excludedScale n U A
  let K:=jointScoreConst p
  have kp:0<K:=jointScoreConst_pos _
  have δp(n:ℕ)(hn:0<n):0<δ n:=
    div_pos up (pow_pos (mul_pos (zero_lt_one.trans_le A1) (by exact_mod_cast hn)) _)
  have δ0(n:ℕ):0≤δ n:=by unfold δ excludedScale;positivity
  let L:=fun n=>K*(1+(δ n)⁻¹)
  have Lp(n:ℕ):0≤L n:=mul_nonneg kp.le (by linarith only [inv_nonneg.mpr (δ0 n)])
  let c:=cosFloor p
  have cp:0<c:=floor_positive p ha hb
  have diag(n:ℕ)(i:Fin n):‖G n i i‖= -(G n i i).im:=
    pure_negative_axis ((genuine_pair_symmetry (S n)) i i) (dissipative ((S n).1 i i))
  have floor(n:ℕ)(i:Fin n):c≤‖G n i i‖:=by rw [diag];exact genuine_self_diss_lower ha hb (S n) i
  have nd(n:ℕ):(jMatrix (k:ℂ) (G n)).det≠0:=det_ne_zero_dissipative (by exact_mod_cast hk.ne' : (k:ℝ)≠0)
    (fun i j=>dissipative ((S n).1 i j))
  refine ⟨c,L,cp,Lp,floor,?_,nd,?_,?_⟩
  · intro n i j ij
    have np:0<n:=Nat.pos_of_ne_zero (by intro e;subst n;exact Fin.elim0 i)
    have safe(a b:Fin n)(diff:a≠b):pairSafe p (δ n) (rpart (w n) b-rpart (w n) a) (apart (w n) a+apart (w n) b):=
      ((rowClear_optimal p (w n) a).mp (lower np (S n) a)).2 b diff
    exact actual_row_cap ha hb (S n) (fun _=>δ n) (fun _=>δp n np) safe i j ij
  · have lim:=exclusion_log_cost up u1 A1
    have top:Tendsto (fun n:ℕ=>Real.log (1+K)/Real.sqrt n+Real.log (1+(δ n)⁻¹)/Real.sqrt n) atTop (𝓝 0):=by
      simpa only [add_zero] using (const_root_decay (Real.log (1+K))).add lim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n:ℕ=>Real.log (1+L n)/Real.sqrt n) tendsto_const_nhds top
    · exact Eventually.of_forall fun n=>div_nonneg (Real.log_nonneg (by linarith only [Lp n])) (Real.sqrt_nonneg n)
    · filter_upwards with n
      have d0:=inv_nonneg.mpr (δ0 n)
      have e:1+L n≤(1+K)*(1+(δ n)⁻¹):=by dsimp [L];nlinarith only [d0]
      have l:=Real.log_le_log (show 0<1+L n by linarith only [Lp n]) e
      rw [Real.log_mul (by positivity) (by linarith)] at l
      rw [←add_div];exact div_le_div_of_nonneg_right l (Real.sqrt_nonneg _)
  · have U:= (genuine_unconditional_determinant_rates hk ha hb hη w S).2
    apply U.congr
    intro n
    have eq:selfBudget (G n)=∏i,selfWeight (G n) i:=by
      unfold selfBudget;apply prod_congr rfl;intro i _;rw [diag];rfl
    simp only [detBudget,eq,rankScale,poleRemovedJacobian,sizeScale,G]
    rfl

#print axioms canonical_score_controls
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

