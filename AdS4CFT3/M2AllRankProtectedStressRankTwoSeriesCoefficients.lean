import AdS4CFT3.M2AllRankProtectedStressRankTwoOPE
import AdS4CFT3.M2FIRankTwoEulerTransform
/-!
# Exact high-degree rank-two center-stripped stress coefficient

The remaining three original quadratic-source color blocks
are one unit axial half-link and two identical gap half-links.
The latter square is the formal geometric series. The
unit half-link is exactly the previously independently
defined central-binomial axial series. Consequently the
actual grouped coefficient is their literal finite convolution,
at every finite power, without evaluating any old sample.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open scoped Classical PowerSeries
open Finset PowerSeries Oscillatory M2AllRankOrdered
open M2FIRankTwo (gap gapMoment)
open M2FIRankTwo.AxialTransform
noncomputable section

theorem halfLink_square_coeff (z:ℝ) (n:ℕ):
    coeff n ((halfLink z)^2)=z^n:=by
  let F:WickSeries:=(halfLink z)^2
  have E:F=1+F*PowerSeries.X*PowerSeries.C z:=by
    have H:=inverse_square_root_link z
    change F*(1-PowerSeries.C z*PowerSeries.X)=1 at H
    linear_combination H
  induction n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply,map_pow,one_half_link,one_pow,pow_zero]
  | succ n ih =>
    change coeff (n+1) F=z^(n+1)
    have H:=congrArg (coeff (n+1)) E
    rw [map_add,coeff_one,if_neg (by omega),zero_add,extend_source z n] at H
    change coeff n F=z^n at ih
    rw [H,ih]
    ring

theorem halfLink_one_derivative:
    2*(1-M2FIRankTwo.AxialTransform.x)*M2FIRankTwo.AxialTransform.d (halfLink 1)=halfLink 1:=by
  let F:=halfLink (1:ℝ)
  have F0:F≠0:=by
    intro Z
    have T:=one_half_link (1:ℝ)
    change constantCoeff F=1 at T
    rw [Z,map_zero] at T
    norm_num at T
  have H:F^2*(1-M2FIRankTwo.AxialTransform.x)=1:=by
    have T:=inverse_square_root_link (1:ℝ)
    change F^2*linkDen 1=1 at T
    rwa [linkDen,map_one,one_mul] at T
  have D:=congrArg M2FIRankTwo.AxialTransform.d H
  rw [pow_two] at D
  simp only [Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,
    show M2FIRankTwo.AxialTransform.d M2FIRankTwo.AxialTransform.x=1 from PowerSeries.derivative_X] at D
  apply mul_left_cancel₀ F0
  linear_combination D

theorem halfLink_one_step (n:ℕ):
    (2*((n:ℝ)+1))*coeff (n+1) (halfLink 1)=
      (2*(n:ℝ)+1)*coeff n (halfLink 1):=by
  have H:=halfLink_one_derivative
  rw [show 2*(1-M2FIRankTwo.AxialTransform.x)*M2FIRankTwo.AxialTransform.d (halfLink 1)=
      2*M2FIRankTwo.AxialTransform.d (halfLink 1)-2*M2FIRankTwo.AxialTransform.euler (halfLink 1) by
    unfold M2FIRankTwo.AxialTransform.euler;ring] at H
  have C:=congrArg (coeff n) H
  simp only [map_sub,coeff_ofNat_mul,M2FIRankTwo.AxialTransform.coeff_euler,coeff_derivative] at C
  linarith

theorem halfLink_one_axial (n:ℕ):coeff n (halfLink 1)=binomialAxial n:=by
  induction n with
  | zero=>simp [coeff_zero_eq_constantCoeff_apply,one_half_link,binomialAxial,Nat.centralBinom]
  | succ n ih=>
    have H:=halfLink_one_step n
    have B:=binomial_step n
    rw [ih] at H
    apply mul_left_cancel₀ (show (2:ℝ)*((n:ℝ)+1)≠0 by positivity)
    linear_combination H-B

theorem rank_two_relative_series (x:Vec 2) (i:Fin 2):
    relativeSeries x i=halfLink 1*(halfLink (gapMoment 1 (gap x)))^2:=by
  rw [relative_series_independent x i (0:Fin 2)]
  unfold relativeSeries
  rw [show remainingBlocks (0:Fin 2)={(0,1),(1,0),(1,1)} by decide]
  norm_num [prod_insert,thermal_diag,(rank_two_offdiag x).1,(rank_two_offdiag x).2]
  ring

theorem rank_two_relative_convolution (x:Vec 2) (i:Fin 2) (m:ℕ):
    relativeMoment x i m=(m.factorial:ℝ)^2*
      ∑k∈range (m+1),gapMoment k (gap x)*binomialAxial (m-k):=by
  unfold relativeMoment
  rw [rank_two_relative_series,mul_comm (halfLink (1:ℝ)) ((halfLink (gapMoment 1 (gap x)))^2),coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b=>coeff a ((halfLink (gapMoment 1 (gap x)))^2)*coeff b (halfLink 1))]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [halfLink_square_coeff,halfLink_one_axial]
  congr 1
  unfold gapMoment
  rw [←pow_mul]

end
end AdS4CFT3.M2AllRankProtectedStressBounds
