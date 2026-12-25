import AdS4CFT3.MellinOddKKRegularAngularRowPolynomial
/-!
# Original inverse row equals the exact polynomial ratio

This bridge uses the actual normalized observation rather than
a different marker formula. Its hypotheses are the physical
regular even incoming spin, positive angular parameter and
nonnegative even spin loss. The edge N=0 is a separate exact
formula, retaining the original inverse's true zero-displacement
case.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrunedShellNormalizedReadout (observed readout)
open MellinOddKKFiniteEnvelopeInverse (inverse)
noncomputable section

theorem observation_cancel {z:ℚ} (hz:1/2<z) (m D N x:ℕ)
    (H:D≤m) (N0:0<N) (HN:N≤2*D) (HX:x≤N):
    let M:=2*m
    let a:=z+(M:ℚ)-D
    poch (2*a+x) (N-1)*observed z M D x=
      (obsPoly z D x).eval (M:ℚ)*tailComplement a D N x/
        (tailDenominatorPoly z D N).eval (M:ℚ):=by
  let M:=2*m
  let a:=z+(M:ℚ)-D
  have M0:2*(D:ℚ)≤M:=by exact_mod_cast (show 2*D≤M by unfold M;omega)
  have A0:0<a:=by unfold a;linarith [Nat.cast_nonneg (α:=ℚ) D]
  change poch (2*a+x) (N-1)*observed z M D x=
    (obsPoly z D x).eval (M:ℚ)*tailComplement a D N x/
      (tailDenominatorPoly z D N).eval (M:ℚ)
  rw [observed_exact z m D x H,obsDenominator_eval,tailDenominatorPoly_eval]
  exact tail_cancel A0 D N x N0 HN HX _

theorem rowPositive_exact {z:ℚ} (hz:1/2<z) (m D N:ℕ)
    (H:D≤m) (N0:0<N) (HN:N≤2*D):
    let M:=2*m
    readout z M D (M-2*D+N)=
      (rowNumeratorPoly z D N).eval (M:ℚ)/(rowDenominatorPoly z D N).eval (M:ℚ):=by
  let M:=2*m
  let s:=M-2*D
  let a:=z+(M:ℚ)-D
  have HM:2*D≤M:=by unfold M;omega
  have Q:2*(D:ℚ)≤M:=by exact_mod_cast HM
  have A0:0<a:=by unfold a;linarith [Nat.cast_nonneg (α:=ℚ) D]
  change readout z M D (s+N)=_
  unfold readout inverse
  dsimp only
  change (if s+N<s then 0 else if s+N-s=0 then observed z M D 0 else _)=_
  rw [if_neg (by omega:¬s+N<s),show s+N-s=N by omega,if_neg N0.ne']
  have S:z+(D:ℚ)+s=a:=by unfold a s;rw [Nat.cast_sub HM];push_cast;ring
  unfold MellinOddKKClosedCollinearInverse.scalar
  rw [S]
  unfold rowNumeratorPoly rowDenominatorPoly
  rw [eval_mul,eval_mul,rowScalarNumerator_eval,rowScalarDenominator_eval,rowDifferencePoly_eval]
  have E:(∑x∈range (N+1),(-1:ℚ)^(N-x)*(N.choose x:ℚ)*
      poch (2*a+x) (N-1)*observed z M D x)=
      (∑x∈range (N+1),(-1:ℚ)^(N-x)*(N.choose x:ℚ)*
        (obsPoly z D x).eval (M:ℚ)*tailComplement a D N x)/
        (tailDenominatorPoly z D N).eval (M:ℚ):=by
    rw [sum_div]
    apply sum_congr rfl
    intro x hx
    have HX:x≤N:=by have:=mem_range.mp hx;omega
    calc
      _=((-1:ℚ)^(N-x)*(N.choose x:ℚ))*
         (poch (2*a+x) (N-1)*observed z M D x):=by ring
      _=_:=by rw [observation_cancel hz m D N x H N0 HN HX];ring
  rw [E]
  change (poch a N^2/((N.factorial:ℚ)*poch (2*a) (2*N-1)))*_=
    (poch a N^2/N.factorial)*_/(poch (2*a) (2*N-1)*_)
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem rowZero_exact (z:ℚ) (m D:ℕ) (H:D≤m):
    let M:=2*m
    readout z M D (M-2*D)=
      (obsPoly z D 0).eval (M:ℚ)/(obsDenominator z D 0).eval (M:ℚ):=by
  let M:=2*m
  change readout z M D (M-2*D)=_
  unfold readout inverse
  simp only [lt_self_iff_false,Nat.sub_self,ite_false,if_true]
  exact observed_exact z m D 0 H

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
