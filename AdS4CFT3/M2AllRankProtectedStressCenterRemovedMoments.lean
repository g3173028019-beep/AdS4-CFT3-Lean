import AdS4CFT3.M2AllRankProtectedStressCenterRemovedSeries
/-!
# True center-stripped grouped stress averages at finite rank

The exact unit half-link factor is removed before integrating.
The relative source moments equal the original full moments
minus their explicit free-center terms, not a factorized
approximation of the four-point average. The positive measure
continues to be the true original interacting Cartan minor.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Oscillatory MeasureTheory M2AllRankOrdered QuantumGas M2AllRankTraceGram
noncomputable section
variable {N:ℕ}

def relativeG (N:ℕ):ℝ:=G N-1/2
def relativeA (N:ℕ):ℝ:=A N-2*G N-1/2

theorem average_add {f g:Vec N→ℝ} (F:Tame (fun x=>(f x:ℂ)))
    (H:Tame (fun x=>(g x:ℂ))):
    average (fun x=>f x+g x)=average f+average g:=by
  unfold average
  simp only [mul_add]
  rw [integral_add (real_minor_integrable F) (real_minor_integrable H),add_div]

theorem relative_G_actual (i:Fin N):
    average (fun x:Vec N=>relativeMoment x i 1)=relativeG N:=by
  simp_rw [relative_first]
  unfold relativeG
  rw [G_actual]
  rw [show (fun x:Vec N=>quadraticWick x-1/2)=(fun x=>1*quadraticWick x+(-1/2)) by
    funext x;ring]
  rw [average_affine (quadratic_tame N)]
  ring

theorem relative_A_actual (i:Fin N):
    average (fun x:Vec N=>relativeMoment x i 2)=relativeA N:=by
  simp_rw [relative_second_subtraction]
  unfold relativeA
  rw [G_actual,A_actual]
  have E:(fun x:Vec N=>extremalMoment x 2-2*quadraticWick x-1/2)=
    (fun x=>extremalMoment x 2+((-2)*quadraticWick x+(-1/2))):=by
    funext x
    ring
  rw [E,average_add (fourth_tame N) (affine_tame (quadratic_tame N) (-2) (-1/2)),
    average_affine (quadratic_tame N)]
  ring

theorem relative_G_bounds (N:ℕ):
    ((N:ℝ)-1)/2≤relativeG N ∧ relativeG N≤((N:ℝ)^2-1)/2:=by
  unfold relativeG
  constructor <;> linarith [(G_bounds N).1,(G_bounds N).2]

theorem relative_G_positive {N:ℕ} (H:2≤N):0<relativeG N:=by
  have P:2≤(N:ℝ):=by exact_mod_cast H
  linarith [(relative_G_bounds N).1]

theorem relative_A_lower (N:ℕ):2*relativeG N^2+(N:ℝ)-1≤relativeA N:=by
  unfold relativeG relativeA
  nlinarith [A_lower N]

theorem rank_one_relative_zero:relativeG 1=0∧relativeA 1=0:=by
  unfold relativeG relativeA
  rw [rank_one_actual.1,rank_one_actual.2]
  norm_num

end
end AdS4CFT3.M2AllRankProtectedStressBounds
