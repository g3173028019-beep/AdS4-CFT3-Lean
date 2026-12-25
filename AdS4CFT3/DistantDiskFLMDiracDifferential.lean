import AdS4CFT3.DistantDiskFLMDiracClifford

/-!
# The free massless Euclidean Dirac Green kernel away from the source

Each scalar coefficient of the slash numerator is differentiated
before applying the Clifford contraction. Thus the free field
satisfies the actual first-order equation at separated points.
The contact delta normalization 1/(2π²) is the usual QFT Green
input; no new distributional normalization is postulated.
-/
noncomputable section
open Real Complex Matrix
open scoped BigOperators
namespace AdS4CFT3.DistantDiskFLM.DiracImage

def shift (X : V) (i : Fin 4) (t : ℝ) : V := fun j=>X j+t*δ i j
def radialCoefficient (X : V) (i : Fin 4) := X i/(normSq X)^2
def jacobian (X : V) (i j : Fin 4) := δ i j/(normSq X)^2-4*X i*X j/(normSq X)^3
def principal (X : V) : M := ∑i:Fin 4,(radialCoefficient X i:ℂ) • gamma i
def diracDerivative (X : V) : M := ∑i:Fin 4,∑j:Fin 4,(jacobian X i j:ℂ) • (gamma i*gamma j)

theorem shift_zero (X : V) (i : Fin 4) : shift X i 0=X := by funext j; simp [shift]
theorem norm_shift (X : V) (i : Fin 4) (t : ℝ) : normSq (shift X i t)=normSq X+2*X i*t+t^2 := by
  fin_cases i <;> simp [normSq,Fin.sum_univ_four,shift,δ] <;> ring

theorem actual_jacobian (X : V) (P : 0<normSq X) (i j : Fin 4) :
    HasDerivAt (fun t=>radialCoefficient (shift X i t) j) (jacobian X i j) 0 := by
  have B : HasDerivAt (fun t=>normSq (shift X i t)) (2*X i) 0 := by
    simp_rw [norm_shift]
    have D:=hasDerivAt_id' (0:ℝ)
    apply ((((D.const_mul (2*X i)).const_add (normSq X)).fun_add (D.fun_pow 2))).congr_deriv; simp
  have N:=((hasDerivAt_id' (0:ℝ)).mul_const (δ i j)).const_add (X j)
  have Q : normSq (shift X i 0)≠0 := by rw [shift_zero]; exact P.ne'
  unfold radialCoefficient
  apply (N.fun_div (B.fun_pow 2) (pow_ne_zero 2 Q)).congr_deriv
  rw [shift_zero]; unfold jacobian; simp; field_simp [P.ne'] <;> ring

theorem slash_squared (X : V) : slash X*slash X=(normSq X:ℂ) • (1:M) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [slash,gamma,perm,phase,Fin.sum_univ_four,normSq,Matrix.mul_apply,Complex.ofReal_add,Complex.ofReal_pow] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem principal_normalized (X : V) :
    principal X=(1/(normSq X:ℂ)^2) • slash X := by
  unfold principal radialCoefficient slash; rw [Finset.smul_sum]; apply Finset.sum_congr rfl
  intro i _; rw [smul_smul]; congr 1; push_cast; ring

theorem dirac_contraction (X : V) (P : 0<normSq X) : diracDerivative X=0 := by
  have D : (∑i:Fin 4,∑j:Fin 4,(δ i j:ℂ) • (gamma i*gamma j))=(4:ℂ) • (1:M) := by
    simp [Fin.sum_univ_four,δ,gamma_square]; ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply,Matrix.ofNat_apply]
  have S : (∑i:Fin 4,∑j:Fin 4,((X i*X j:ℝ):ℂ) • (gamma i*gamma j))=slash X*slash X := by
    unfold slash; rw [Matrix.sum_mul]; apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mul_sum]; apply Finset.sum_congr rfl; intro j _
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.ofReal_mul]
  have H : diracDerivative X=
      (1/(normSq X:ℂ)^2) • (∑i:Fin 4,∑j:Fin 4,(δ i j:ℂ) • (gamma i*gamma j))-
      (4/(normSq X:ℂ)^3) • (∑i:Fin 4,∑j:Fin 4,((X i*X j:ℝ):ℂ) • (gamma i*gamma j)) := by
    unfold diracDerivative; simp only [Finset.smul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [smul_smul,smul_smul,←sub_smul]; congr 1; unfold jacobian; push_cast; ring
  rw [H,D,S,slash_squared,smul_smul,smul_smul,←sub_smul]
  have Q : (normSq X:ℂ)≠0:=by exact_mod_cast P.ne'
  field_simp [Q]; simp

#print axioms actual_jacobian
#print axioms slash_squared
#print axioms dirac_contraction
end AdS4CFT3.DistantDiskFLM.DiracImage
