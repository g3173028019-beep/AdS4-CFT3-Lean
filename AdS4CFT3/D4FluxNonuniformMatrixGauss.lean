import AdS4CFT3.D4FluxNonuniformFlavorSymplectic

/-! # Both color currents of the actual SU(2)-rotated split-monopole doublet

A left color is occupied and two right colors carry different flux.
Starting from the full rotated bifundamental matrices, the two traces
of the matter density agree but their color distributions differ:
the left sees both populations while each right color sees just one.
Subtracting the two node Gauss constraints is what leaves the *other*
population in each equation for the gauge differences. The same
moment maps give the opposite-flavor mass term in the BPS equations. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonuniformMatrixGauss
open Matrix Complex
open ABJM (ColorMatrix)
open D4FluxNonuniformFlavorSymplectic (Spin fields partner herm)
abbrev M:=ColorMatrix 2
def D (a b:ℂ):M:=!![a,0;0,b]
def mag (ψ:ℂ):ℂ:=ψ*star ψ
theorem mag_value (ψ:ℂ):mag ψ=(normSq ψ:ℂ):=by simpa [mag,Complex.star_def] using Complex.mul_conj ψ
def leftMoment (ψ χ:ℂ) (b:Spin) (g₀ g₁:ℂ):M:=
  ∑a:Fin 2,star (fields ψ χ b a)*D g₀ g₁*fields ψ χ b a
def rightMoment (ψ χ:ℂ) (b:Spin):M:=
  ∑a:Fin 2,fields ψ χ b a*star (fields ψ χ b a)
theorem left_matrix {b:Spin} (norm:herm b b=1) (ψ χ g₀ g₁:ℂ):
    leftMoment ψ χ b g₀ g₁=D (g₀*mag ψ+g₁*mag χ) 0 := by
  change star (b 0)*b 0+star (b 1)*b 1=1 at norm
  simp only [Complex.star_def] at norm
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [leftMoment,D,fields,partner,mag,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,Complex.star_def] <;>
    try linear_combination (g₀*(ψ*(starRingEnd ℂ) ψ)+g₁*(χ*(starRingEnd ℂ) χ))*norm
theorem right_matrix {b:Spin} (norm:herm b b=1) (ψ χ:ℂ):
    rightMoment ψ χ b=D (mag ψ) (mag χ) := by
  change star (b 0)*b 0+star (b 1)*b 1=1 at norm
  simp only [Complex.star_def] at norm
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [rightMoment,D,fields,partner,mag,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,Complex.star_def] <;>
    first | linear_combination (ψ*(starRingEnd ℂ) ψ)*norm | linear_combination (χ*(starRingEnd ℂ) χ)*norm | ring
theorem difference {b:Spin} (norm:herm b b=1) (ψ χ g₀ g₁:ℂ):
    let A:=leftMoment ψ χ b g₀ g₁
    let B:=D g₀ g₁*rightMoment ψ χ b
    (A 0 0-B 0 0,A 0 0-B 1 1)=(g₁*mag χ,g₀*mag ψ) := by
  dsimp only;rw [left_matrix norm,right_matrix norm]
  apply Prod.ext <;>simp [D,Matrix.mul_apply,Fin.sum_univ_two]
/-- Sign convention Dtφ=i diag(g₀,g₁)φ. The Hermitian matter charge
    at the left node is i((Dtφ)†φ−φ†Dtφ). -/
def time (g₀ g₁:ℝ) (X:M):M:=I•(D g₀ g₁*X)
def leftCurrent (g₀ g₁:ℝ) (ψ χ:ℂ) (b:Spin):M:=I•∑a:Fin 2,
    (star (time g₀ g₁ (fields ψ χ b a))*fields ψ χ b a-star (fields ψ χ b a)*time g₀ g₁ (fields ψ χ b a))
def rightCurrent (g₀ g₁:ℝ) (ψ χ:ℂ) (b:Spin):M:=I•∑a:Fin 2,
    (fields ψ χ b a*star (time g₀ g₁ (fields ψ χ b a))-time g₀ g₁ (fields ψ χ b a)*star (fields ψ χ b a))
theorem selfadjoint (g₀ g₁:ℝ):star (D g₀ g₁)=D g₀ g₁ := by
  ext i j;fin_cases i <;>fin_cases j <;>simp [D,Matrix.star_eq_conjTranspose]
theorem left_current (g₀ g₁:ℝ) (ψ χ:ℂ) (b:Spin):
    leftCurrent g₀ g₁ ψ χ b=(2:ℂ)•leftMoment ψ χ b g₀ g₁ := by
  simp only [leftCurrent,leftMoment,time,Finset.smul_sum,star_smul,star_mul,selfadjoint,Matrix.smul_mul,
    Matrix.mul_smul,←Matrix.mul_assoc,Complex.star_def,Complex.conj_I,smul_sub,smul_smul]
  apply Finset.sum_congr rfl;intro a _
  simp [Complex.I_mul_I,←sub_smul,two_smul]
theorem right_current (g₀ g₁:ℝ) (ψ χ:ℂ) (b:Spin):
    rightCurrent g₀ g₁ ψ χ b=rightMoment ψ χ b*D g₀ g₁+D g₀ g₁*rightMoment ψ χ b := by
  simp only [rightCurrent,rightMoment,time,Finset.smul_sum,star_smul,star_mul,selfadjoint,Matrix.smul_mul,
    Matrix.mul_smul,Complex.star_def,Complex.conj_I,smul_sub,smul_smul,Finset.sum_mul,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro a _
  simp [Complex.I_mul_I,Matrix.mul_assoc]
end AdS4CFT3.D4FluxNonuniformMatrixGauss
#print axioms AdS4CFT3.D4FluxNonuniformMatrixGauss.left_current
#print axioms AdS4CFT3.D4FluxNonuniformMatrixGauss.right_current
