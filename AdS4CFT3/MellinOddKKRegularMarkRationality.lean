import AdS4CFT3.MellinOddKKRegularBetaRationality
/-!
# Physical regular angular row has a pole-free polynomial pair

The original finite Newton mark, short beta tilt and exact
inverse collinear scalar all have positive denominators on
M≥2D. This proves the mathematical rational-function claim
for the actual symbolic regular-spin angular row, rather
than simply treating its arithmetic expression as a formal
fraction. The denominator does not vanish anywhere on this
physical ray, so polynomial cross-multiplication is sound.
-/
namespace AdS4CFT3.MellinOddKKRegularMarkRationality
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKRegularRationalDomain
open MellinOddKKRegularSpinRationalMarks (column markedCoeff mark obs scalar rowRational)
open MellinOddKKRegularBetaRationality (short_rat)
noncomputable section

theorem column_rat (B:ℚ) {z:ℚ} (hz:0<z) (D k:ℕ):
    RatOn B (fun J=>column z J D k):=by
  unfold column
  apply div (mul (const B (poch (z+k) D)) (rising (sub (add (const B z) (var B)) (const B k)) D))
    (const B ((poch z D)^2))
  intro J H
  exact pow_ne_zero _ (positive hz D).ne'

theorem coeff_rat (B:ℚ) {z:ℚ} (hz:0<z) (D j:ℕ):
    RatOn B (fun J=>markedCoeff z J D j):=by
  unfold markedCoeff
  apply mul (div (falling (var B) j) (const B j.factorial) (by intros;positivity))
  apply sum
  intro k _
  exact mul (const B ((-1:ℚ)^(j-k)*(j.choose k:ℚ))) (column_rat B hz D k)

theorem mark_rat {z:ℚ} (hz:1/2<z) (D x h:ℕ):
    RatOn (2*(D:ℚ)) (fun J=>mark z J D x h):=by
  let B:ℚ:=2*(D:ℚ)
  let a:ℚ→ℚ:=fun J=>z+J-D
  have A:RatOn B a:=sub (add (const B z) (var B)) (const B D)
  have P:∀J,B≤J→0<a J:=by intro J H;unfold a B at *;linarith [Nat.cast_nonneg (α:=ℚ) D]
  have V:RatOn B (fun J=>a J+h):=add A (const B h)
  have VP:∀J,B≤J→0<a J+h:=fun J H=>by positivity [P J H]
  have Q:RatOn B (fun J=>poch (2*a J+x) h):=rising (add (mul (const B 2) A) (const B x)) h
  have QP:∀J,B≤J→poch (2*a J+x) h≠0:=fun J H=>(positive (by positivity [P J H]) h).ne'
  unfold mark
  change RatOn B (fun J=>markedCoeff z J D (2*D-h)*(x.descFactorial h:ℚ)/
    poch (2*a J+x) h*MellinOddKKAllShiftedBetaTilt.short (z-1/2) (a J+h) (2*D-h) (x-h))
  exact mul (div (mul (coeff_rat B (by linarith:0<z) D (2*D-h))
      (const B (x.descFactorial h:ℚ))) Q QP)
    (short_rat (const B (z-1/2)) V (fun _ _=>by linarith) VP (2*D-h) (x-h))

theorem observation_rat {z:ℚ} (hz:1/2<z) (D x:ℕ):
    RatOn (2*(D:ℚ)) (fun J=>obs z J D x):=by
  unfold obs
  apply sum
  intro u _
  exact mark_rat hz D x _

theorem scalar_rat {B:ℚ} {a:ℚ→ℚ} (A:RatOn B a) (P:∀J,B≤J→0<a J) (N:ℕ):
    RatOn B (fun J=>scalar (a J) N):=by
  unfold scalar
  apply div (pow (rising A N) 2)
    (mul (const B N.factorial) (rising (mul (const B 2) A) (2*N-1)))
  intro J H
  exact mul_ne_zero (by positivity) (positive (by positivity [P J H]) _).ne'

theorem row_rat {z:ℚ} (hz:1/2<z) (D k:ℕ):
    RatOn (2*(D:ℚ)) (fun M=>rowRational z M D k):=by
  let B:ℚ:=2*(D:ℚ)
  let N:=2*(D-k)
  let a:ℚ→ℚ:=fun M=>z+M-D
  have A:RatOn B a:=sub (add (const B z) (var B)) (const B D)
  have P:∀J,B≤J→0<a J:=by intro J H;unfold a B at *;linarith [Nat.cast_nonneg (α:=ℚ) D]
  unfold rowRational
  by_cases E:N=0
  · simp only [show 2*(D-k)=N by rfl,E,ite_true]
    exact observation_rat hz D 0
  · simp only [show 2*(D-k)=N by rfl,E,ite_false]
    apply mul (scalar_rat A P N)
    apply sum
    intro x _
    exact mul (mul (const B ((-1:ℚ)^(N-x)*(N.choose x:ℚ)))
      (rising (add (mul (const B 2) A) (const B x)) (N-1))) (observation_rat hz D x)

#print axioms row_rat
end
end AdS4CFT3.MellinOddKKRegularMarkRationality
