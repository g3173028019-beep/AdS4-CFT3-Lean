import AdS4CFT3.MellinOddKKRegularRationalDomain
/-!
# Pole-free rationality of the actual short angular beta tilt

Both positive physical beta parameters may be regular rational
functions of spin. Every denominator in the genuine centered
insertion/tilt formula is strictly positive on that ray.
Consequently the actual short angular expression itself has
an admissible polynomial numerator/denominator certificate,
not merely a formal division expression with possible poles.
-/
namespace AdS4CFT3.MellinOddKKRegularBetaRationality
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKRegularRationalDomain
open MellinOddKKAllShiftedBetaTilt (base insertion short)
noncomputable section
variable {B:ℚ} {u v:ℚ→ℚ}

theorem rec (U:RatOn B u) (V:RatOn B v)
    (hu:∀x,B≤x→0<u x) (hv:∀x,B≤x→0<v x) (d:ℕ):
    RatOn B (fun x=>MellinOddKKWeightedBetaEvenShift.rec (u x) (v x) d):=by
  unfold MellinOddKKWeightedBetaEvenShift.rec
  apply div (rising (sub (add (add U V) (const B d)) (const B 1)) d)
    (mul (rising U d) (rising V d))
  intro x H
  exact mul_ne_zero (positive (hu x H) _).ne' (positive (hv x H) _).ne'

theorem shiftFactor (V:RatOn B v) (hv:∀x,B≤x→0<v x) (j:ℕ):
    RatOn B (fun x=>MellinOddKKAllCenteredBetaInsertions.shiftFactor (v x) j):=by
  unfold MellinOddKKAllCenteredBetaInsertions.shiftFactor
  apply div (mul (const B ((-1:ℚ)^j)) (rising V j)) (rising (add V (const B (1/2))) j)
  intro x H
  exact (positive (by linarith [hv x H]) j).ne'

theorem base_rat (U:RatOn B u) (V:RatOn B v)
    (hu:∀x,B≤x→0<u x) (hv:∀x,B≤x→0<v x) (n:ℕ):
    RatOn B (fun x=>base (u x) (v x) n):=by
  let d:=n/2
  have U1:RatOn B (fun x=>u x+1/2):=add U (const B (1/2))
  have V1:RatOn B (fun x=>v x+1/2):=add V (const B (1/2))
  have V3:RatOn B (fun x=>v x+3/2):=add V (const B (3/2))
  have hu1:∀x,B≤x→0<u x+1/2:=fun x H=>by linarith [hu x H]
  have hv1:∀x,B≤x→0<v x+1/2:=fun x H=>by linarith [hv x H]
  have hv3:∀x,B≤x→0<v x+3/2:=fun x H=>by linarith [hv x H]
  unfold base
  by_cases E:n%2=0
  · simp only [E,ite_true]
    exact mul (const B ((1/4:ℚ)^d*poch (1/2) d)) (rec U1 V1 hu1 hv1 d)
  · simp only [E,ite_false]
    exact mul (div (const B (-(1/2:ℚ)^(2*d+1)*(((2*d+1:ℕ):ℚ)/2)*poch (1/2) d))
      V1 (fun x H=>(hv1 x H).ne')) (rec U1 V3 hu1 hv3 d)

theorem insertion_rat (U:RatOn B u) (V:RatOn B v)
    (hu:∀x,B≤x→0<u x) (hv:∀x,B≤x→0<v x) (n b:ℕ):
    RatOn B (fun x=>insertion (u x) (v x) n b):=by
  unfold insertion
  by_cases E:(n+b)%2=0
  · simp only [E,ite_true]
    apply sum
    intro j _
    exact mul (mul (const B ((b/2).choose j:ℚ)) (shiftFactor V hv j))
      (base_rat U (add V (const B j)) hu (fun x H=>by positivity [hv x H]) n)
  · simp only [E,ite_false]
    exact const B 0

theorem short_rat (U:RatOn B u) (V:RatOn B v)
    (hu:∀x,B≤x→0<u x) (hv:∀x,B≤x→0<v x) (n t:ℕ):
    RatOn B (fun x=>short (u x) (v x) n t):=by
  have BV:RatOn B (fun x=>MellinOddKKDirichletNodeFunctional.B (v x) (v x) t 0):=by
    unfold MellinOddKKDirichletNodeFunctional.B
    apply div (mul (rising V t) (rising V 0)) (rising (add V V) (t+0))
    intro x H
    exact (positive (by linarith [hv x H]) _).ne'
  have BP:∀x,B≤x→MellinOddKKDirichletNodeFunctional.B (v x) (v x) t 0≠0:=by
    intro x H
    unfold MellinOddKKDirichletNodeFunctional.B
    exact (div_pos (mul_pos (positive (hv x H) _) (positive (hv x H) _))
      (positive (by linarith [hv x H]) _)).ne'
  unfold short
  apply mul (div (const B ((1/2:ℚ)^t)) BV BP)
  apply sum
  intro b _
  exact mul (const B ((-1:ℚ)^b*(t.choose b:ℚ))) (insertion_rat U V hu hv n b)

#print axioms short_rat
end
end AdS4CFT3.MellinOddKKRegularBetaRationality
