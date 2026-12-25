import AdS4CFT3.D4FluxRaritaHopfPolynomialCharge

/-! # Genuine Hopf weight projections commute with the polynomial operators

The weight mask is finite coefficient tabulation, not a formal
projection whose equivariance is presumed. Exact coefficient
calculation proves its commutation with null D, dual slash, and
the vector tangency contraction. In the vector source the extra
vector index contributes its own ±1. Thus an unrestricted
preimage can be projected onto a prescribed deck character
without changing a target already in that character. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfPolynomialProjection
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaHopfPolynomialDirac (nullD)
open D4FluxRaritaHopfPolynomialCharge
open D4FluxRaritaHopfNullClifford
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxEightCliffordChiralRealization (Ket flip)
open MvPolynomial

variable (P:ℤ→Prop) [DecidablePred P]
def mask (f:F):F:=
  fun c b=>∑e∈(f c b).support,if P (totalWeight c b e) then monomial e ((f c b).coeff e) else 0
theorem coeff_mask (f:F) (c:Bool) (b:Ket) (e:Ex):
    (mask P f c b).coeff e=if P (totalWeight c b e) then (f c b).coeff e else 0:=by
  classical
  simp only [mask,MvPolynomial.coeff_sum]
  by_cases H:e∈(f c b).support
  · rw [Finset.sum_eq_single e]
    · split <;>simp_all
    · intro j _ he
      by_cases A:P (totalWeight c b j) <;>simp [A,coeff_monomial,Ne.symm he]
    · simp [H]
  · have Z:(f c b).coeff e=0:=notMem_support_iff.mp H
    simp only [Z,ite_self]
    apply Finset.sum_eq_zero
    intro j hj
    have E:j≠e:=fun h=>H (h ▸ hj)
    by_cases A:P (totalWeight c b j) <;>simp [A,coeff_monomial,Ne.symm E]
theorem mask_selected (f:F):selected P (mask P f):=by
  intro c b e H
  by_contra N
  exact H (by simp [coeff_mask,N])
theorem mask_fixed (f:F) (h:selected P f):mask P f=f:=by
  funext c b
  ext e
  rw [coeff_mask]
  split
  · rfl
  · symm;by_contra N
    exact ‹¬P (totalWeight c b e)› (h c b e N)
theorem mask_linear_add (f g:F):mask P (f+g)=mask P f+mask P g:=by
  funext c b
  ext e
  simp only [coeff_mask,Pi.add_apply,MvPolynomial.coeff_add]
  split <;>simp_all
theorem mask_linear_smul (r:ℂ) (f:F):mask P (r • f)=r • mask P f:=by
  funext c b
  ext e
  simp only [coeff_mask,Pi.smul_apply,MvPolynomial.coeff_smul]
  split <;>simp_all
def projection:F→ₗ[ℂ] F where
  toFun:=mask P
  map_add':=mask_linear_add P
  map_smul':=mask_linear_smul P

theorem D_mask (f:F):nullD (mask P f)=mask P (nullD f):=by
  funext c b;ext e
  rw [coeff_mask,coeff_dirac,coeff_dirac]
  rw [show (if P (totalWeight c b e) then
      ∑i:Axis,(coefficient c i b:ℂ)*
        ((f (!c) (flip i b)).coeff (e+Finsupp.single i 1)*(e i+1:ℂ)) else 0)=
    ∑i:Axis,if P (totalWeight c b e) then (coefficient c i b:ℂ)*
        ((f (!c) (flip i b)).coeff (e+Finsupp.single i 1)*(e i+1:ℂ)) else 0 by
    by_cases H:P (totalWeight c b e) <;>simp [H]]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_mask]
  cases H:active c i b
  · simp [coefficient_zero H]
  · rw [dirac_charge c i b e H]
    split <;>simp_all

theorem coeff_slash (f:F) (c:Bool) (b:Ket) (e:Ex):
    (nullSlash f c b).coeff e=∑i:Axis,if i∈e.support then
      ((coefficient c (dual i) b:ℂ)/2)*((f (!c) (flip (dual i) b)).coeff (e-Finsupp.single i 1)) else 0:=by
  classical
  simp only [nullSlash,MvPolynomial.coeff_sum,mul_assoc,coeff_X_mul',coeff_C_mul]
theorem slash_mask (f:F):nullSlash (mask P f)=mask P (nullSlash f):=by
  classical
  funext c b;ext e
  rw [coeff_mask,coeff_slash,coeff_slash]
  rw [show (if P (totalWeight c b e) then ∑i:Axis,if i∈e.support then
      ((coefficient c (dual i) b:ℂ)/2)*((f (!c) (flip (dual i) b)).coeff (e-Finsupp.single i 1)) else 0
      else 0)=∑i:Axis,if P (totalWeight c b e) then (if i∈e.support then
      ((coefficient c (dual i) b:ℂ)/2)*((f (!c) (flip (dual i) b)).coeff (e-Finsupp.single i 1)) else 0) else 0 by
    by_cases H:P (totalWeight c b e) <;>simp [H]]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H:i∈e.support
  · simp only [H,if_true,coeff_mask]
    cases A:active c (dual i) b
    · simp [coefficient_zero A]
    · rw [slash_charge c i b e A (Finsupp.mem_support_iff.mp H)]
      split <;>simp_all
  · simp [H]
def vectorMask (w:Axis→F) (i:Axis):F:=mask (fun q=>P (q+vectorWeight i)) (w i)
def nullTangent (w:Axis→F):F:=fun c b=>∑i:Axis,X i*w i c b
theorem tangent_mask (w:Axis→F):nullTangent (vectorMask P w)=mask P (nullTangent w):=by
  classical
  funext c b;ext e
  simp only [coeff_mask,nullTangent,MvPolynomial.coeff_sum,coeff_X_mul']
  rw [show (if P (totalWeight c b e) then ∑i:Axis,if i∈e.support then
      (w i c b).coeff (e-Finsupp.single i 1) else 0 else 0)=
      ∑i:Axis,if P (totalWeight c b e) then
        (if i∈e.support then (w i c b).coeff (e-Finsupp.single i 1) else 0) else 0 by
    by_cases H:P (totalWeight c b e) <;>simp [H]]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H:i∈e.support
  · simp only [H,if_true,vectorMask,coeff_mask]
    have E:totalWeight c b (e-Finsupp.single i 1)+vectorWeight i=totalWeight c b e:=by
      unfold totalWeight;rw [weight_diff e i (Finsupp.mem_support_iff.mp H)];ring
    rw [E]
  · simp [H]
end AdS4CFT3.D4FluxRaritaHopfPolynomialProjection
#print axioms AdS4CFT3.D4FluxRaritaHopfPolynomialProjection.D_mask
#print axioms AdS4CFT3.D4FluxRaritaHopfPolynomialProjection.tangent_mask
