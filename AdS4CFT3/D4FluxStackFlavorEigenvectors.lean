import AdS4CFT3.D4FluxAllStrataDressingSpace

/-! # Flavor eigenvectors as genuine polynomials in all color fields

The occupation basis was obtained by gauge-covariant diagonal
restriction and inverse interpolation. Its vectors are nevertheless
actual, generally non-diagonal matrix polynomials. On every pair of
field matrices, not just on the Cartan gauge slice, scaling the two
physical flavors produces the predicted eigenvalue. This is the
input needed to multiply characters of independently charged stacks. -/
noncomputable section
namespace AdS4CFT3.D4FluxStackFlavorEigenvectors
open MvPolynomial
open D4FluxAnyRankWeylCoefficientSpace (space States amp transform representative injective)
open D4FluxTwoBlockDressingDictionary (basis coefficient)
open D4FluxAnyRankFlavorAction (t weight action intertwines)
open D4FluxIndependentBlockSeparation (Field wave tabulate)
def scaled {n:ℕ} (r:ℂ) (x:Field n):Field n:=fun i=>t r i.1*x i
def eigen {n p:ℕ} (r:ℂ) (s:States n p):ℂ:=weight r (representative s)
theorem kronecker {n p:ℕ} (s t:States n p):amp (basis n p s) t=if s=t then 1 else 0 := by
  rw [←coefficient];simp [Finsupp.single_apply,eq_comm]
theorem eigenvector {n p:ℕ} (r:ℂ) (s:States n p):
    action n p r (basis n p s)=eigen r s •basis n p s := by
  apply injective n p;funext u;rw [intertwines,map_smul]
  change eigen r u * amp (basis n p s) u=eigen r s * amp (basis n p s) u
  rw [kronecker];split_ifs with e
  · rw [e]
  · simp
theorem scaled_eval {n p:ℕ} (r:ℂ) (F:space n p) (x:Field n):
    tabulate n p (action n p r F) x=tabulate n p F (scaled r x) :=by
  change eval x (D4FluxAnyRankFlavorAction.diagonalize (fun i:D4FluxTwoFlavorColorLaw.Ind n=>t r i.1) F.val)=eval (fun i=>t r i.1*x i) F.val
  exact D4FluxAnyRankFlavorAction.weighted_eval (fun i:D4FluxTwoFlavorColorLaw.Ind n=>t r i.1) x F.val
theorem polynomial_eigen {n p:ℕ} (r:ℂ) (s:States n p) (x:Field n):
    wave s (scaled r x)=eigen r s*wave s x := by
  unfold wave;rw [←scaled_eval,eigenvector,map_smul];rfl
theorem sum_eigen (n p:ℕ) (r:ℂ):(∑s:States n p,eigen r s)=D4FluxAnyRankFlavorCharacter.symmetricCharacter n p r := by
  unfold D4FluxAnyRankFlavorCharacter.symmetricCharacter
  simp_rw [D4FluxAnyRankFlavorCharacter.multiset_weight];rfl
end AdS4CFT3.D4FluxStackFlavorEigenvectors
#print axioms AdS4CFT3.D4FluxStackFlavorEigenvectors.polynomial_eigen
