import AdS4CFT3.M2AllRankProtectedStressRankTwoSeriesCoefficients
/-!
# Exact actual higher stress norm of the rank-two relative source

The independent rank-two Fourier-gap coefficients of the
original normalized matrix integral and their already proved
axial resummation are attached to the actual center-removed
quadratic generator. At arbitrary real FI, every finite
grouped power has its true short product normalization.
No assumption of positive oscillatory measure or numerical
power samples is required.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Finset PowerSeries Oscillatory M2AllRankOrdered MassGas
open M2FIRankTwo (gap gapMoment exactGap normalizedGap insert
  physical_polynomial_average all_normalized_moments)
open M2FIRankTwo.AxialTransform
noncomputable section

def rankTwoRelativeReadout (m:ℕ) (ζ:ℝ):ℂ:=
  normalized ζ (fun x:Vec 2=>(relativeMoment x (0:Fin 2) m:ℂ))

theorem relative_actual_all_degrees (m:ℕ) (ζ:ℝ):
    rankTwoRelativeReadout m ζ=
      ((m.factorial:ℝ)^2 * M2FIRankTwo.AxialTransform.relativeMoment m ζ:ℝ):=by
  let F:ℝ→ℝ:=fun t=>(m.factorial:ℝ)^2*
    ∑k∈range (m+1),gapMoment k t*binomialAxial (m-k)
  let a:ℕ→ℝ:=fun k=>(m.factorial:ℝ)^2*binomialAxial (m-k)
  have key:∀t,F t=∑k∈range (m+1),a k*gapMoment k t:=by
    intro t
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    unfold a
    ring
  have E:(fun x:Vec 2=>(relativeMoment x (0:Fin 2) m:ℂ))=
      (fun x=>(F (gap x):ℂ)):=by
    funext x
    rw [rank_two_relative_convolution]
  unfold rankTwoRelativeReadout
  rw [E]
  change insert ζ F/partition 1 2 (2*ζ)=_
  rw [physical_polynomial_average ζ (range (m+1)) id a F key]
  have C:coeff m (M2FIRankTwo.AxialTransform.H ζ)=
      ∑k∈range (m+1),exactGap k ζ*binomialAxial (m-k):=by
    rw [M2FIRankTwo.AxialTransform.H,mul_comm B (M2FIRankTwo.AxialTransform.G ζ),
      coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l=>coeff k (M2FIRankTwo.AxialTransform.G ζ)*coeff l B)]
    simp only [M2FIRankTwo.AxialTransform.G,B,coeff_mk]
  rw [←exact_resummation m ζ,C,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [all_normalized_moments]
  unfold a
  simp only [id_eq]
  push_cast
  ring

theorem rank_two_relative_readout_positive (m:ℕ) (ζ:ℝ):
    0<(rankTwoRelativeReadout m ζ).re:=by
  rw [relative_actual_all_degrees,Complex.ofReal_re]
  apply mul_pos (by positivity)
  unfold M2FIRankTwo.AxialTransform.relativeMoment
  apply prod_pos
  intro k hk
  positivity

theorem rank_two_relative_readout_ladder (m:ℕ) (ζ:ℝ):
    ((2*(m:ℂ)+3))*rankTwoRelativeReadout (m+1) ζ=
      2*((m:ℂ)+1)*(((m:ℂ)+1)^2+(ζ:ℂ)^2)*rankTwoRelativeReadout m ζ:=by
  rw [relative_actual_all_degrees,relative_actual_all_degrees]
  unfold M2FIRankTwo.AxialTransform.relativeMoment
  rw [prod_range_succ,Nat.factorial_succ]
  push_cast
  have H:2*(m:ℂ)+2≠0:=by exact_mod_cast (show (2*(m:ℝ)+2)≠0 by positivity)
  have K:2*(m:ℂ)+3≠0:=by exact_mod_cast (show (2*(m:ℝ)+3)≠0 by positivity)
  field_simp [H,K] <;> ring

end
end AdS4CFT3.M2AllRankProtectedStressBounds
