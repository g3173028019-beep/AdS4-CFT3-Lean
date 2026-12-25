import AdS4CFT3.D4FluxActualResidualPlethysticCoefficient
import AdS4CFT3.D4FluxActualMultiflavorGeneratorCount

/-! # All actual holomorphic gauge-ring coefficients as shell product

The row alphabet at degree cutoff D and nonzero level k is the
actual disjoint union of all k*m shells with 0≤m≤floor(D/k).
Each shell has binomial(k*m+3,3) distinct four-flavor monomials.
Thus the finite product counting *actual* degree-D polynomial
operators is the standard truncated boson product over KK
holomorphic charges. The particle-number fugacity remains finite
rank; the y degree is twice the protected scalar conformal energy
under the standard classical BPS weight convention. This is not
the full interacting superconformal index. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualResidualHilbertShellProduct
open MvPolynomial
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualVeroneseBraneLetters (degreeKRows)
open D4FluxActualMultiflavorGeneratorCount (row_shell_count)
open D4FluxActualResidualPlethysticCoefficient (CountPoly index factor truncated actual_hilbert_plethystic)
open D4FluxActualResidualHilbertSpace (sector)
variable (N k D:ℕ) [NeZero k]
theorem shell_index (r:RowAlphabet k D):
    ∃j:Fin (D/k+1),weight r.val=k*j.val:=by
  obtain ⟨m,hm⟩:=r.property.1
  have T:k*m≤D:=hm ▸ r.property.2
  have E:m≤D/k:=(Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne k))).mpr (by rwa [mul_comm])
  exact ⟨⟨m,Nat.lt_succ_of_le E⟩,hm⟩
def fromShell (s:Σj:Fin (D/k+1),degreeKRows (k*j.val)):RowAlphabet k D:=
  ⟨s.2.val,⟨s.1.val,s.2.property⟩,by
    rw [s.2.property,mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne k))).mp (Nat.lt_succ_iff.mp s.1.isLt)⟩
theorem heq_shell {i j:Fin (D/k+1)} (E:i=j) (r:D4FluxActualMultiflavorResidualRing.Row)
    (H:weight r=k*i.val) (K:weight r=k*j.val):
    HEq (⟨r,H⟩:degreeKRows (k*i.val)) (⟨r,K⟩:degreeKRows (k*j.val)):=by
  subst j;rfl
def shellEquiv:RowAlphabet k D≃Σj:Fin (D/k+1),degreeKRows (k*j.val) where
  toFun r:=⟨Classical.choose (shell_index k D r),⟨r.val,Classical.choose_spec (shell_index k D r)⟩⟩
  invFun:=fromShell k D
  left_inv r:=Subtype.ext rfl
  right_inv s:=by
    rcases s with ⟨j,⟨r,H⟩⟩
    let q:=fromShell k D ⟨j,⟨r,H⟩⟩
    let i:=Classical.choose (shell_index k D q)
    have I:weight r=k*i.val:=Classical.choose_spec (shell_index k D q)
    have J:i=j:=Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne k)) (I.symm.trans H))
    exact Sigma.ext J (heq_shell k D J r I H)
def oneShell (m:ℕ):CountPoly:=∑a:Fin (N+1),monomial (index a.val (a.val*(k*m))) 1
theorem shell_factor (s:Σj:Fin (D/k+1),degreeKRows (k*j.val)):
    factor N k D (fromShell k D s)=oneShell N k s.1.val:=by
  unfold factor oneShell
  apply Finset.sum_congr rfl;intro a _
  have H:weight (fromShell k D s).val=k*s.1.val:=s.2.property
  rw [H]
theorem exact_shell_product:
    truncated N k D=
      ∏j:Fin (D/k+1),(oneShell N k j.val)^((k*j.val+3).choose 3):=by
  rw [truncated]
  calc
    _=∏s:(Σj:Fin (D/k+1),degreeKRows (k*j.val)),factor N k D (fromShell k D s):=
      (Equiv.prod_comp (shellEquiv k D).symm (factor N k D)).symm
    _=_:=by
      simp_rw [shell_factor]
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl;intro j _
      simp [Finset.prod_const,row_shell_count]
theorem physical_Hilbert_coefficient:
    Module.finrank ℂ (sector N k D)=
      (∏j:Fin (D/k+1),(oneShell N k j.val)^((k*j.val+3).choose 3)).coeff (index N D):=by
  rw [actual_hilbert_plethystic,exact_shell_product]
end AdS4CFT3.D4FluxActualResidualHilbertShellProduct
#print axioms AdS4CFT3.D4FluxActualResidualHilbertShellProduct.physical_Hilbert_coefficient
