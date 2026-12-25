import AdS4CFT3.MellinOddKKPrimaryColumnCollapse
/-!
# Count the original Mack column occupancy before doing the signed sum

An angular descendant shell has an additional weight depending on
a+c and J−2r−a−c. Mark the first column by an auxiliary indeterminate
z. Changing basis from z^k to (z−1)^j turns that dependence into its
finite forward differences. The remaining factor uses the same
cancelling row combination as on the primary edge.
-/
namespace AdS4CFT3.MellinOddKKDescendantColumnMarker
open Polynomial Finset
open MellinOddKKPrimaryColumnCollapse (choose4 power4)
noncomputable section
variable {R:Type*} [CommRing R]

def mark (f:ℕ→R): R[X] →ₗ[R] R:=
  Polynomial.lsum (fun n=>LinearMap.toSpanSingleton R R (f n))

theorem mono (f:ℕ→R) (c:R) (n:ℕ):mark f (C c*X^n)=c*f n:=by
  rw [C_mul_X_pow_eq_monomial]
  simp [mark,Polynomial.lsum_apply,LinearMap.toSpanSingleton_apply,smul_eq_mul]

theorem extract (f:ℕ→R) (c:R) (p:R[X]):mark f (C c*p)=c*mark f p:=by
  rw [←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

def delta (f:ℕ→R) (j:ℕ):R:=
  ∑i∈range (j+1),(-1:R)^(j-i)*(j.choose i:R)*f i

theorem shifted (f:ℕ→R) (j:ℕ):mark f ((X-1)^j)=delta f j:=by
  rw [sub_eq_add_neg,add_pow,map_sum];unfold delta
  apply sum_congr rfl;intro i hi
  rw [show (X:R[X])^i*(-1)^(j-i)*(j.choose i:R[X])=
       C ((-1:R)^(j-i)*(j.choose i:R))*X^i by simp;ring,mono]

def weighted (f:ℕ→R) (A B C D:R) (M:ℕ):R:=
  ∑a∈range (M+1),∑b∈range (M-a+1),∑c∈range (M-a-b+1),
    (choose4 M a b c:R)*A^a*B^b*C^c*D^(M-a-b-c)*f (a+c)

theorem four (f:ℕ→R) (A B C₀ D:R) (M:ℕ):
    mark f ((C A*X+C B+C C₀*X+C D)^M)=weighted f A B C₀ D M:=by
  rw [power4];unfold weighted;simp only [map_sum]
  apply sum_congr rfl;intro a ha
  apply sum_congr rfl;intro b hb
  apply sum_congr rfl;intro c hc
  have H:(choose4 M a b c:R[X])*(C A*X)^a*(C B)^b*(C C₀*X)^c*(C D)^(M-a-b-c)=
      C ((choose4 M a b c:R)*A^a*B^b*C₀^c*D^(M-a-b-c))*X^(a+c):=by
    simp only [map_mul,map_pow,map_natCast,pow_add,mul_pow];ring
  rw [H,mono]

/-- General identity for the actual occupancy field. It remains true
at zero energies and at negative or vanishing angular coefficients. -/
theorem change_basis (f:ℕ→R) (A B C₀ D:R) (M:ℕ):
    weighted f A B C₀ D M=
      ∑j∈range (M+1),(M.choose j:R)*delta f j*(A+C₀)^j*(A+B+C₀+D)^(M-j):=by
  rw [←four]
  have P:C A*X+C B+C C₀*X+C D=C (A+C₀)*(X-1)+C (A+B+C₀+D):=by
    simp only [map_add];ring
  rw [P,add_pow,map_sum]
  apply sum_congr rfl;intro j hj
  rw [show (C (A+C₀)*(X-1))^j*C (A+B+C₀+D)^(M-j)*(M.choose j:R[X])=
    C ((M.choose j:R)*(A+C₀)^j*(A+B+C₀+D)^(M-j))*(X-1)^j by
      simp only [mul_pow,map_mul,map_pow,map_natCast];ring,extract,shifted];ring

#print axioms change_basis
end
end AdS4CFT3.MellinOddKKDescendantColumnMarker
