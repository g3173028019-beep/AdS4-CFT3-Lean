import AdS4CFT3.ThermalQuasinormal
import Mathlib.RingTheory.Binomial
import Mathlib.Data.Nat.Choose.Vandermonde

/-! A genuine terminating radial polynomial for each BF quasinormal mode.
Its horizon value is evaluated, not prescribed, by generalized Vandermonde;
at the collided pole the amplitude is the central binomial coefficient. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter Polynomial
open scoped Topology BigOperators
noncomputable section

lemma bfChoose_step (v:ℂ)(j:ℕ):
    Ring.choose v (j+1)=Ring.choose v j*(v-(j:ℂ))/((j:ℂ)+1):=by
  apply (eq_div_iff j.cast_add_one_ne_zero).mpr
  have J:=Ring.choose_smul_choose v (n:=j+1) (k:=j) (by omega)
  simpa only[Nat.choose_succ_self_right,Nat.add_sub_cancel_left,Ring.choose_one_right,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm (↑j+1:ℂ)] using J
lemma bf_mode_coefficient (n j:ℕ)(v:ℂ):
    modeCoefficient (-(n:ℂ)) (-v) 1 j=Ring.choose (n:ℂ) j*Ring.choose v j:=by
  induction j with
  | zero=>simp [modeCoefficient,Ring.choose_zero_right]
  | succ j H=>
    rw[modeCoefficient,H,bfChoose_step,bfChoose_step]
    field_simp [j.cast_add_one_ne_zero,show 1+(j:ℂ)≠0 by rw[add_comm];exact j.cast_add_one_ne_zero] <;> ring
lemma bf_poly_vandermonde (n:ℕ)(v:ℂ):
    (modePoly n (-v) 1).eval 1=Ring.choose (v+(n:ℂ)) n:=by
  classical
  have H:=Ring.add_choose_eq (r:=v) (s:=(n:ℂ)) n (Commute.all _ _)
  rw[Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at H
  rw[H,modePoly,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl;intro j J
  simp only[Polynomial.eval_monomial,one_pow,mul_one,bf_mode_coefficient,Ring.choose_natCast]
  have E:=Nat.choose_symm (Finset.mem_range_succ_iff.mp J)
  rw[E];ring
theorem saturated_horizon_amplitude (n:ℕ)(k:ℝ):
    (qPoly n 0 k).eval 1=Ring.choose (2*(n:ℂ)+I*(k:ℂ)) n:=by
  let v:ℂ:=(n:ℂ)+I*(k:ℂ)
  have V:qB n k= -v:=by unfold qB v;ring
  rw[qPoly,V,show qC 0=1 by norm_num [qC],bf_poly_vandermonde,show v+(n:ℂ)=2*(n:ℂ)+I*(k:ℂ) by unfold v;ring]
lemma bfChoose_ne (n:ℕ){v:ℂ}(V:(n:ℝ)-1<v.re):Ring.choose v n≠0:=by
  induction n with
  | zero=>simp [Ring.choose_zero_right]
  | succ n H=>
    have X:(n:ℝ)<v.re:=by push_cast at V;linarith
    have Y:v-(n:ℂ)≠0:=sub_ne_zero.mpr (by intro Q;rw[Q,Complex.natCast_re] at X;exact lt_irrefl _ X)
    rw[bfChoose_step];exact div_ne_zero (mul_ne_zero (H (by linarith)) Y) n.cast_add_one_ne_zero
lemma bf_qhorizon_nonzero (n:ℕ)(k:ℝ):(qPoly n 0 k).eval 1≠0:=by
  rw[saturated_horizon_amplitude];apply bfChoose_ne;simp [Complex.mul_re];linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma bf_collided_amplitude (n:ℕ):(qPoly n 0 0).eval 1=((2*n).choose n:ℂ):=by
  rw[saturated_horizon_amplitude,Complex.ofReal_zero,mul_zero,add_zero,←Nat.cast_ofNat (R:=ℂ) (n:=2),←Nat.cast_mul,Ring.choose_natCast]
#print axioms saturated_horizon_amplitude
end
end AdS4CFT3.Scalar.Thermal
