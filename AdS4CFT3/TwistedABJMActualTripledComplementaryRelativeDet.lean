import AdS4CFT3.TwistedABJMActualTripledComplementaryGaugeError
import AdS4CFT3.TwistedABJMActualTripledComplementaryInverseGap

/-! # One-sided transverse versus neutral logdet control, without bounding either determinant
The wall-aligned gauge has same determinant as neutral. Its difference
from the true twisted matrix has entries bounded by 2C after the exact
near-wall pair cancellation. Multiplication by the true twisted inverse
has sup action norm bounded by 1+32N²C/(c d²), giving
 log|det neutral|-log|det transverse|≤2N log(1+32N²C/(c d²)).
This is the direction needed by the mixed handle pressure lower bound;
no two-sided comparison or microscopic uniform wall distance is used. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset Matrix TwistedEnergy
open AdS4CFT3.Twisted.CyclicSector.GeneralEscape (matrix_sup_action_det_bound_sharp)
variable {N k:ℕ}
set_option backward.isDefEq.respectTransparency false

theorem matrix_entry_bound_sup_action {I:Type*}[Fintype I](M:Matrix I I ℂ){C:ℝ}(C0:0≤C)
    (E:∀i j,‖M i j‖≤C)(w:I→ℂ):‖M.mulVec w‖≤(Fintype.card I:ℝ)*C*‖w‖:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    ‖M.mulVec w i‖≤∑j:I,‖M i j*w j‖:=norm_sum_le _ _
    _≤∑j:I,C*‖w‖:=sum_le_sum fun j _=>by
      rw [norm_mul]
      exact mul_le_mul (E i j) (norm_le_pi_norm w j) (norm_nonneg _) C0
    _=_:=by simp [mul_assoc]

theorem gauge_error_sup_action(k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)(δ:Fin N→ℝ)
    {C:ℝ}(C0:0≤C)(B:safePairBudget g δ C)(w:Vec N):
    ‖(gaugeNeutralMatrix k g (wallColorPhase p δ)-twistedMatrix k g p).mulVec w‖≤4*(N:ℝ)*C*‖w‖:=by
  have E:=matrix_entry_bound_sup_action (gaugeNeutralMatrix k g (wallColorPhase p δ)-twistedMatrix k g p)
    (C:=2*C) (by positivity) (actual_gauge_error_entry k g p U δ C0 B) w
  rw [Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at E
  nlinarith

theorem matrix_inverse_perturbation_sup_bound {I:Type*}[Fintype I][DecidableEq I]
    (T G:Matrix I I ℂ)(TD:IsUnit T.det){K C:ℝ}(K0:0≤K)
    (Inv:∀w:I→ℂ,‖T⁻¹.mulVec w‖≤K*‖w‖)
    (Err:∀w:I→ℂ,‖(G-T).mulVec w‖≤C*‖w‖)(w:I→ℂ):
    ‖(T⁻¹*G).mulVec w‖≤(1+K*C)*‖w‖:=by
  have E:T⁻¹*G=1+T⁻¹*(G-T):=by
    rw [Matrix.mul_sub,Matrix.nonsing_inv_mul _ TD]
    abel
  rw [E,Matrix.add_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec]
  let e: I→ℂ:=(G-T).mulVec w
  change ‖w+T⁻¹.mulVec e‖≤_
  have A:‖T⁻¹.mulVec e‖≤K*‖e‖:=Inv e
  have B:‖e‖≤C*‖w‖:=Err w
  calc
    _≤‖w‖+‖T⁻¹.mulVec e‖:=norm_add_le w (T⁻¹.mulVec e)
    _≤‖w‖+K*‖e‖:=by linarith only [A]
    _≤‖w‖+K*(C*‖w‖):=by linarith only [mul_le_mul_of_nonneg_left B K0]
    _=_:=by ring

attribute [local irreducible] twistedMatrix gaugeNeutralMatrix wallColorPhase in
theorem complementary_preconditioned_neutral_bound(hk:0<k)(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)
    (P:p 0≠p 1){c C:ℝ}(c0:0<c)(C0:0≤C)(D:∀i j a,0< -(g a i j).im)(S:∀i a,c≤ -(g a i i).im)
    (δ:Fin N→ℝ)(B:safePairBudget g δ C)(w:Vec N):
    ‖((twistedMatrix k g p)⁻¹*gaugeNeutralMatrix k g (wallColorPhase p δ)).mulVec w‖≤
      (1+(8*(N:ℝ)/(c*‖p 0-p 1‖^2))*(4*(N:ℝ)*C))*‖w‖:=by
  let T:=twistedMatrix k g p
  let G:=gaugeNeutralMatrix k g (wallColorPhase p δ)
  let K:ℝ:=8*(N:ℝ)/(c*‖p 0-p 1‖^2)
  have K0:0≤K:=by positivity
  have TD:IsUnit T.det:=isUnit_iff_ne_zero.mpr (actual_twisted_matrix_det_nonzero hk g p U D)
  exact matrix_inverse_perturbation_sup_bound T G TD (K:=K) (C:=4*(N:ℝ)*C) K0
    (actual_twisted_inverse_bound hk g p U P c0 D S) (gauge_error_sup_action k g p U δ C0 B) w

attribute [local irreducible] twistedMatrix gaugeNeutralMatrix wallColorPhase in
theorem actual_complementary_neutral_logdet_relative(hk:0<k)(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)
    (P:p 0≠p 1){c C:ℝ}(c0:0<c)(C0:0≤C)(D:∀i j a,0< -(g a i j).im)(S:∀i a,c≤ -(g a i i).im)
    (δ:Fin N→ℝ)(B:safePairBudget g δ C):
    Real.log ‖(twistedMatrix k g (fun _=>1)).det‖-Real.log ‖(twistedMatrix k g p).det‖≤
      2*(N:ℝ)*Real.log (1+(8*(N:ℝ)/(c*‖p 0-p 1‖^2))*(4*(N:ℝ)*C)):=by
  let T:=twistedMatrix k g p
  let G:=gaugeNeutralMatrix k g (wallColorPhase p δ)
  let K:ℝ:=8*(N:ℝ)/(c*‖p 0-p 1‖^2)
  let M:ℝ:=1+K*(4*(N:ℝ)*C)
  have Mp:0<M:=by positivity
  have TD:T.det≠0:=actual_twisted_matrix_det_nonzero hk g p U D
  have GD:G.det≠0:=by
    rw [gauge_neutral_det_eq _ _ _ (wallColorPhase_unit p U δ)]
    exact actual_twisted_matrix_det_nonzero hk g (fun _=>1) (fun _=>norm_one) D
  have H:=matrix_sup_action_det_bound_sharp (T⁻¹*G) Mp.le
    (complementary_preconditioned_neutral_bound hk g p U P c0 C0 D S δ B)
  rw [Fintype.card_sum,Fintype.card_fin,←two_mul] at H
  have F:T.det*(T⁻¹*G).det=G.det:=by
    rw [Matrix.det_mul,←mul_assoc,mul_comm T.det T⁻¹.det,Matrix.det_nonsing_inv_mul_det _ (isUnit_iff_ne_zero.mpr TD),one_mul]
  have E:=mul_le_mul_of_nonneg_left H (norm_nonneg T.det)
  rw [←norm_mul,F] at E
  have L:=Real.log_le_log (norm_pos_iff.mpr GD) E
  rw [Real.log_mul (norm_ne_zero_iff.mpr TD) (pow_ne_zero _ Mp.ne'),Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at L
  rw [←gauge_neutral_det_eq _ _ _ (wallColorPhase_unit p U δ)]
  change Real.log ‖G.det‖-Real.log ‖T.det‖≤2*(N:ℝ)*Real.log M
  linarith

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.actual_complementary_neutral_logdet_relative
