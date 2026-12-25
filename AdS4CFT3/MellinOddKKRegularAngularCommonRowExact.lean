import AdS4CFT3.MellinOddKKRegularAngularShiftedRow
/-!
# Common angular denominator attached to every actual radial shell

The shifted local spin is still even and regular. The chosen
denominator is the same for all r≤k≤d. Its degree is bounded
by 2d+2N (or 2d at N=0), while each numerator retains an
r-sensitive bound 5d−3r+3N; in particular ≤11d. This preserves
the original true readout at the specified outgoing spin.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem localRow_exact {A:ℚ} (HA:1/2<A) (m D N:ℕ)
    (H:D≤m) (HN:N≤2*D):
    let M:=2*m
    readout A M D (M-2*D+N)=
      (localRowNumerator A D N).eval (M:ℚ)/
        (localRowDenominator A D N).eval (M:ℚ):=by
  dsimp only
  unfold localRowNumerator localRowDenominator
  split_ifs with E
  · rw [E]
    exact rowZero_exact A m D H
  · exact rowPositive_exact HA m D N H (by omega) HN

theorem localRowNumerator_degree (A:ℚ) (D N:ℕ):
    (localRowNumerator A D N).natDegree≤5*D+3*N:=by
  unfold localRowNumerator
  split_ifs with H
  · exact (obsPoly_degree A D 0).trans (by omega)
  · unfold rowNumeratorPoly
    exact (natDegree_mul_le_of_le (rowScalarNumerator_degree A D N)
      (rowDifferencePoly_degree A D N)).trans (by omega)

theorem commonRowNumerator_degree_sharp (A:ℚ) (d N r:ℕ) (R:r≤d):
    (commonRowNumerator A d N r).natDegree≤5*(d-r)+3*N+2*r:=by
  unfold commonRowNumerator missingRadialTail
  exact natDegree_mul_le_of_le
    ((shiftSpin_degree _ _).trans (localRowNumerator_degree (A+r) (d-r) N))
    (affineRisingPoly_degree 2 _ _)

theorem commonRowNumerator_degree (A:ℚ) (d N r:ℕ) (R:r≤d) (HN:N≤2*d):
    (commonRowNumerator A d N r).natDegree≤11*d:=
  (commonRowNumerator_degree_sharp A d N r R).trans (by omega)

theorem commonRowDenominator_degree_sharp (A:ℚ) (d N:ℕ):
    (commonRowDenominator A d N).natDegree≤2*d+2*N:=by
  unfold commonRowDenominator
  have E:=natDegree_mul_le_of_le (rowScalarDenominator_degree A d N)
    (affineRisingPoly_degree 2 (commonTailBase A d N) (commonTailLength d N))
  unfold commonTailLength at E ⊢
  split_ifs at E ⊢ <;> omega

theorem commonRow_exact {A:ℚ} (HA:1/2<A) (j d k r:ℕ)
    (H:d≤j) (K:k≤d) (R:r≤k):
    let J:=2*j;let N:=2*(d-k)
    readout (A+r) (J-2*r) (d-r) (J-2*k)=
      (commonRowNumerator A d N r).eval (J:ℚ)/
        (commonRowDenominator A d N).eval (J:ℚ):=by
  let J:=2*j;let N:=2*(d-k)
  let M:=J-2*r;let D:=d-r
  have HJ:2*d≤J:=by unfold J;omega
  have HJQ:2*(d:ℚ)≤J:=by exact_mod_cast HJ
  have RD:r≤d:=by omega
  have RM:2*r≤J:=by omega
  have MA:M=2*(j-r):=by unfold M J;omega
  have ND:N≤2*D:=by unfold N D;omega
  have LA:J-2*k=M-2*D+N:=by unfold M D N;omega
  have D0:D≤j-r:=by unfold D;omega
  have HM:((M:ℕ):ℚ)=(J:ℚ)-2*r:=by unfold M;rw [Nat.cast_sub RM];push_cast;ring
  have E:=localRow_exact (A:=A+r) (by linarith [Nat.cast_nonneg (α:=ℚ) r]) (j-r) D N D0 ND
  dsimp only at E
  rw [←MA] at E
  change readout (A+r) M D (J-2*k)=_
  rw [LA,E,HM,commonRow_factor A J d N r RD]
  unfold commonRowNumerator
  rw [eval_mul,shiftSpin_eval]
  have P:(localRowDenominator (A+r) D N).eval ((J:ℚ)-2*r)≠0 := by
    rw [localRowDenominator_eval]
    exact (commonRow_positive (by linarith [Nat.cast_nonneg (α:=ℚ) r]) D N
      (by unfold D;rw [Nat.cast_sub RD];linarith)).ne'
  have T:(missingRadialTail A d N r).eval (J:ℚ)≠0:=by
    intro Z
    have C:=commonRow_positive HA d N HJQ
    rw [commonRow_factor A J d N r RD,Z,mul_zero] at C
    exact (lt_irrefl 0) C
  change _=(_*_)/((localRowDenominator (A+r) D N).eval ((J:ℚ)-2*r)*_)
  field_simp [P,T]
  rfl

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
