import AdS4CFT3.M2AllRankProtectedStressPositiveMeasure
/-!
# Actual finite-rank grouped stress moments and strict determinant bounds

G and A are exactly the original normalized groupedReadout at
zero FI and levels 1 and 2 (the same terms used as microscopicTwo
and microscopicFour in the named physical Ward reconstruction).
The fourth moment retains both the actual quadratic variance
and the thermal diagonal contribution N. These statements
are genuine inequalities of the defined localized correlators.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Finset Oscillatory MeasureTheory
open M2AllRankOrdered M2AllRankTraceGram
noncomputable section
variable {N:ℕ}

def G (N:ℕ):ℝ:=(groupedReadout N 1 0).re
def A (N:ℕ):ℝ:=(groupedReadout N 2 0).re

theorem G_actual (N:ℕ):G N=average (fun x:Vec N=>quadraticWick x):=by
  unfold G
  rw [original_two_leg_readout,average_actual]

theorem A_actual (N:ℕ):A N=average (fun x:Vec N=>extremalMoment x 2):=by
  unfold A groupedReadout
  exact average_actual _

theorem quadratic_tame (N:ℕ):Tame (fun x:Vec N=>(quadraticWick x:ℂ)):=by
  have H:=tame_sum (univ:Finset (Block N))
    (fun p x=>(thermalSquare x p:ℂ)) (fun p _=>thermal_contact_tame p)
  have T:=H.mul (tame_const (N:=N) (1/2:ℂ))
  convert T using 1
  funext x
  rw [quadratic_integrand]
  change (((∑p:Block N,thermalSquare x p)/2:ℝ):ℂ)=_
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_ofNat]
  ring

theorem quadratic_sq_tame (N:ℕ):Tame (fun x:Vec N=>((quadraticWick x^2:ℝ):ℂ)):=by
  simpa only [Complex.ofReal_pow] using (quadratic_tame N).power 2

theorem fourth_tame (N:ℕ):Tame (fun x:Vec N=>(extremalMoment x 2:ℂ)):=by
  have W:=tame_sum (univ:Finset (Block N)) (fun p x=>((thermalSquare x p:ℂ)^2))
    (fun p _=>(thermal_contact_tame p).power 2)
  have T:=((tame_const (N:=N) (2:ℂ)).mul (quadratic_sq_tame N)).add W
  convert T using 1
  funext x
  rw [second_grouped_exact]
  push_cast
  rfl

theorem G_bounds (N:ℕ):(N:ℝ)/2≤G N ∧ G N≤(N:ℝ)^2/2:=by
  rw [G_actual]
  have L:=average_mono (tame_const (N:=N) (((N:ℝ)/2:ℝ):ℂ)) (quadratic_tame N)
    (fun x=>(quadratic_bounds x).1)
  have U:=average_mono (quadratic_tame N) (tame_const (N:=N) ((((N:ℝ)^2/2):ℝ):ℂ))
    (fun x=>(quadratic_bounds x).2)
  rw [average_const] at L U
  exact ⟨L,U⟩

theorem G_positive {N:ℕ} (H:0<N):0<G N:=by
  have P:0<(N:ℝ):=by exact_mod_cast H
  linarith [(G_bounds N).1]

theorem A_lower (N:ℕ):2*G N^2+N≤A N:=by
  rw [A_actual,G_actual]
  have L:=average_mono
    (affine_tame (quadratic_sq_tame N) 2 (N:ℝ)) (fourth_tame N)
    (fourth_contact_lower (N:=N))
  rw [average_affine (quadratic_sq_tame N)] at L
  have J:=actual_mean_square_lower (quadratic_tame N)
  linarith

theorem A_upper (N:ℕ):A N≤((N:ℝ)^2+2)*G N:=by
  rw [A_actual,G_actual]
  have P (x:Vec N):extremalMoment x 2≤((N:ℝ)^2+2)*quadraticWick x:=by
    have L:=fourth_contact_upper x
    have Q0:0≤quadraticWick x:=(by linarith [(quadratic_bounds x).1,Nat.cast_nonneg (α:=ℝ) N])
    have U:= (quadratic_bounds x).2
    nlinarith [mul_nonneg Q0 (sub_nonneg.mpr U)]
  have U:=average_mono (fourth_tame N) (affine_tame (quadratic_tame N) ((N:ℝ)^2+2) 0)
    (fun x=>by simpa only [add_zero] using P x)
  rw [average_affine (quadratic_tame N),add_zero] at U
  exact U

theorem rank_one_actual:G 1=1/2 ∧ A 1=3/2:=by
  rw [G_actual,A_actual]
  have E:(fun x:Vec 1=>quadraticWick x)=(fun _=>1/2):=by
    funext x
    exact (rank_one_moments x).1
  have H:(fun x:Vec 1=>extremalMoment x 2)=(fun _=>3/2):=by
    funext x
    exact (rank_one_moments x).2
  rw [E,H,average_const,average_const]
  exact ⟨rfl,rfl⟩

end
end AdS4CFT3.M2AllRankProtectedStressBounds
