import AdS4CFT3.MellinOddRRAllOddBarnesOuterCore
/-!
# Exact low-r outer sums including the next physical odd shell

For r=0 the actual polynomial has the two factors needed
to cancel the half-Gamma denominator. For r=1 the
single surviving half-Gamma denominator is also canceled
by its independently computed exact source factor.
The remaining outer series are finite positive
reciprocal-Gamma combinations; no data fit is used.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesOuterLow
open Real Finset
open MellinOddRRAllOddBarnesOuterCore (A Y common outer tailTerm tailAnswer tail_sum)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddBarnesColumnGamma (poly)
noncomputable section

def value0 (n:ℕ):ℝ:=common 0 n*(-2835/64)*
  (4*tailAnswer 2 (Y 0 n)+3*tailAnswer 1 (Y 0 n))

def value1 (n:ℕ):ℝ:=common 1 n*(42525/128)*
  (155*tailAnswer 1 (Y 1 n)+126*tailAnswer 2 (Y 1 n)+16*tailAnswer 3 (Y 1 n))

theorem term0 (n j:ℕ):
    outer 0 n j=common 0 n*(-2835/64)*
      (4*tailTerm 2 (Y 0 n) j+3*tailTerm 1 (Y 0 n) j):=by
  rw [MellinOddRRAllOddBarnesOuterCore.exact,MellinOddRRAllOddBarnesModePolynomial.r_zero]
  unfold A tailTerm
  push_cast
  norm_num only [Nat.cast_zero,zero_add]
  have E:Gamma ((j:ℝ)+11/2)=((j:ℝ)+9/2)*(j+7/2)*Gamma ((j:ℝ)+7/2):=by
    rw [show (j:ℝ)+11/2=(j+9/2)+1 by ring,Gamma_add_one (by positivity),
      show (j:ℝ)+9/2=(j+7/2)+1 by ring,Gamma_add_one (by positivity)]
    ring
  rw [show (7/2:ℝ)+(j:ℝ)=j+7/2 by ring,E,
    show (2:ℝ)+(j:ℝ)=(j+1)+1 by ring,Gamma_add_one (by positivity:(j:ℝ)+1≠0),
    show (1:ℝ)+(j:ℝ)=j+1 by ring]
  have H:Gamma ((j:ℝ)+7/2)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  field_simp [H] <;> ring

theorem summed0 (n:ℕ):HasSum (outer 0 n) (value0 n):=by
  have H1:=tail_sum (show 0<(2:ℝ) by norm_num) (show (2:ℝ)+2≤Y 0 n by unfold Y;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have H0:=tail_sum (show 0<(1:ℝ) by norm_num) (show (1:ℝ)+2≤Y 0 n by unfold Y;linarith [Nat.cast_nonneg (α:=ℝ) n])
  apply (((H1.mul_left 4).add (H0.mul_left 3)).mul_left (common 0 n*(-2835/64))).congr_fun
  exact term0 n

theorem term1 (n j:ℕ):
    outer 1 n j=common 1 n*(42525/128)*
      (155*tailTerm 1 (Y 1 n) j+126*tailTerm 2 (Y 1 n) j+16*tailTerm 3 (Y 1 n) j):=by
  rw [MellinOddRRAllOddBarnesOuterCore.exact,MellinOddRRAllOddBarnesModePolynomial.r_one]
  unfold A tailTerm
  push_cast
  norm_num only [Nat.cast_one,poch]
  have E:Gamma ((j:ℝ)+11/2)=((j:ℝ)+9/2)*Gamma ((j:ℝ)+9/2):=by
    rw [show (j:ℝ)+11/2=(j+9/2)+1 by ring,Gamma_add_one (by positivity)]
  push_cast
  have G2:Gamma (2+(j:ℝ))=(j+1)*Gamma (1+j):=by
    rw [show (2:ℝ)+j=(1+j)+1 by ring,Gamma_add_one (by positivity)]
    ring
  have G3:Gamma (3+(j:ℝ))=(j+2)*(j+1)*Gamma (1+j):=by
    rw [show (3:ℝ)+j=(2+j)+1 by ring,Gamma_add_one (by positivity),G2]
    ring
  rw [show (9/2:ℝ)+(j:ℝ)=j+9/2 by ring,E,G3,G2,
    show (j:ℝ)+1=1+j by ring]
  have H:Gamma ((j:ℝ)+9/2)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  field_simp [H] <;> ring

theorem summed1 (n:ℕ):HasSum (outer 1 n) (value1 n):=by
  have H0:=tail_sum (show 0<(1:ℝ) by norm_num) (show (1:ℝ)+2≤Y 1 n by unfold Y;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have H1:=tail_sum (show 0<(2:ℝ) by norm_num) (show (2:ℝ)+2≤Y 1 n by unfold Y;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have H2:=tail_sum (show 0<(3:ℝ) by norm_num) (show (3:ℝ)+2≤Y 1 n by unfold Y;linarith [Nat.cast_nonneg (α:=ℝ) n])
  apply ((((H0.mul_left 155).add (H1.mul_left 126)).add (H2.mul_left 16)).mul_left (common 1 n*(42525/128))).congr_fun
  exact term1 n

#print axioms summed0
#print axioms summed1
end
end AdS4CFT3.MellinOddRRAllOddBarnesOuterLow
