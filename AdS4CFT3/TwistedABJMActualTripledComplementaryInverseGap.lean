import AdS4CFT3.TwistedABJMActualTripledComplementaryActionGap
import AdS4CFT3.TwistedABJMActualTripledComplementaryTwistedMatrix
import AdS4CFT3.TwistedABJMActualSharpPreconditionedDeterminant

/-! # Actual twisted matrices have a polynomial inverse and a determinant lower bound
At distinct unit phases and uniformly dissipative true same-color edges,
the action bound gives inverse sup norm no greater than
  8N/(c |p0-p1|²).
The existing exact row-product determinant bound applied to the true
inverse gives log determinant ≥2N log(c|p0-p1|²/(8N)).
No upper bound on any off-diagonal slope or wall distance occurs. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Matrix Finset
open TwistedEnergy
open AdS4CFT3.Twisted.CyclicSector.GeneralEscape (matrix_sup_action_det_bound_sharp)
variable {N k:ℕ}
set_option backward.isDefEq.respectTransparency false

theorem actual_twisted_inverse_bound(hk:0<k)(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)
    (P:p 0≠p 1){c:ℝ}(C:0<c)(D:∀i j a,0< -(g a i j).im)(S:∀i a,c≤ -(g a i i).im)
    (w:Vec N):‖(twistedMatrix k g p)⁻¹.mulVec w‖≤(8*(N:ℝ)/(c*‖p 0-p 1‖^2))*‖w‖:=by
  let J:=twistedMatrix k g p
  have Det:IsUnit J.det:=isUnit_iff_ne_zero.mpr (actual_twisted_matrix_det_nonzero hk g p U D)
  have G:=actual_twisted_action_gap k g p U (J⁻¹.mulVec w) C.le (fun i j a=>(D i j a).le) S
  rw [←actual_twisted_matrix_action k g p] at G
  change c*‖p 0-p 1‖^2*‖J⁻¹.mulVec w‖≤8*(N:ℝ)*‖J.mulVec (J⁻¹.mulVec w)‖ at G
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ Det,Matrix.one_mulVec] at G
  have d:0<c*‖p 0-p 1‖^2:=mul_pos C (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr P)))
  change ‖J⁻¹.mulVec w‖≤_
  rw [div_mul_eq_mul_div,le_div_iff₀ d,mul_comm]
  exact G

theorem actual_twisted_det_lower(hN:0<N)(hk:0<k)(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)
    (P:p 0≠p 1){c:ℝ}(C:0<c)(D:∀i j a,0< -(g a i j).im)(S:∀i a,c≤ -(g a i i).im):
    (c*‖p 0-p 1‖^2/(8*(N:ℝ)))^(2*N)≤‖(twistedMatrix k g p).det‖:=by
  let J:=twistedMatrix k g p
  let B:ℝ:=8*(N:ℝ)/(c*‖p 0-p 1‖^2)
  have d:0<c*‖p 0-p 1‖^2:=mul_pos C (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr P)))
  have b:0<B:=div_pos (by positivity) d
  have Det:IsUnit J.det:=isUnit_iff_ne_zero.mpr (actual_twisted_matrix_det_nonzero hk g p U D)
  have H:=matrix_sup_action_det_bound_sharp J⁻¹ b.le (actual_twisted_inverse_bound hk g p U P C D S)
  rw [Fintype.card_sum,Fintype.card_fin,←two_mul] at H
  have F:‖J⁻¹.det‖*‖J.det‖=1:=by rw [←norm_mul,Matrix.det_nonsing_inv_mul_det _ Det,norm_one]
  have T:=mul_le_mul_of_nonneg_right H (norm_nonneg J.det)
  rw [F] at T
  have W:B⁻¹=c*‖p 0-p 1‖^2/(8*(N:ℝ)):=inv_div _ _
  rw [←W,inv_pow,←one_div,div_le_iff₀ (pow_pos b _),mul_comm]
  exact T

theorem actual_twisted_logdet_lower(hN:0<N)(hk:0<k)(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)
    (P:p 0≠p 1){c:ℝ}(C:0<c)(D:∀i j a,0< -(g a i j).im)(S:∀i a,c≤ -(g a i i).im):
    (2*(N:ℝ))*Real.log (c*‖p 0-p 1‖^2/(8*(N:ℝ)))≤Real.log ‖(twistedMatrix k g p).det‖:=by
  have d:0<c*‖p 0-p 1‖^2:=mul_pos C (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr P)))
  have r:0<c*‖p 0-p 1‖^2/(8*(N:ℝ)):=div_pos d (by positivity)
  have L:=Real.log_le_log (pow_pos r (2*N)) (actual_twisted_det_lower hN hk g p U P C D S)
  rwa [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at L

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.actual_twisted_logdet_lower
