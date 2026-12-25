import AdS4CFT3.D4FluxNonuniformMonopoleCharges
import AdS4CFT3.ABJM

/-! # Pulling back the microscopic symplectic form on the split flux saddle

The two flavor columns rotate respectively by b and its antilinear
SU(2) complement. We evaluate the ordered color traces of δφ∧δπ
plus complex conjugates on these actual matrices, with
π = −i φ† diag(g₁,g₂) in the stationary convention. The subtraction
of the two profile occupations is a consequence, not an input.
The angular integral then reduces to the flux *difference* scale
k(n₁−n₂), not the total charge from the Noether R-current. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonuniformFlavorSymplectic
open Matrix Complex MeasureTheory Set
open ABJM (ColorMatrix)
open D4FluxNonuniformMonopoleBPS (Raw Channels)
open D4FluxNonuniformMonopoleCharges (Boundary symplectic flux integral_charges flavorDensity)
abbrev Spin:=Fin 2→ℂ
def partner (u:Spin):Spin:=![-star (u 1),star (u 0)]
def herm (u v:Spin):ℂ:=star (u 0)*v 0+star (u 1)*v 1
def area (u v:Spin):ℝ:=2*(herm u v).im
def fields (ψ χ:ℂ) (b:Spin) (a:Fin 2):ColorMatrix 2:=
  !![ψ*b a,0;χ*partner b a,0]
def momenta (g₁ g₂:ℝ) (ψ χ:ℂ) (b:Spin) (a:Fin 2):ColorMatrix 2:=
  star (fields ψ χ b a)*diagonal ![-Complex.I*(g₁:ℂ),-Complex.I*(g₂:ℂ)]
def sympTrace (g₁ g₂:ℝ) (ψ χ:ℂ) (u v:Spin):ℝ:=
  2*(∑a:Fin 2,((fields ψ χ u a*momenta g₁ g₂ ψ χ v a).trace-
    (fields ψ χ v a*momenta g₁ g₂ ψ χ u a).trace)).re
theorem conjugate_spin (u v:Spin):herm (partner u) (partner v)=star (herm u v) := by
  simp [herm,partner];ring
theorem anti_area (u v:Spin):area (partner u) (partner v)= -area u v := by
  simp [area,conjugate_spin,Complex.star_def]
theorem entryTrace (g₁ g₂:ℝ) (ψ χ:ℂ) (u v:Spin) (a:Fin 2):
    (fields ψ χ u a*momenta g₁ g₂ ψ χ v a).trace=
    -(I:ℂ)*((g₁:ℂ)*(ψ*star ψ)*u a*star (v a)+(g₂:ℂ)*(χ*star χ)*partner u a*star (partner v a)) := by
  simp [fields,momenta,Matrix.trace,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.mul_diagonal,
    Fin.sum_univ_two,Matrix.diag_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.vecMul,dotProduct];ring
theorem pulled (g₁ g₂:ℝ) (ψ χ:ℂ) (u v:Spin):
    sympTrace g₁ g₂ ψ χ u v= -2*(g₁*normSq ψ-g₂*normSq χ)*area u v := by
  simp only [sympTrace,Fin.sum_univ_two,entryTrace,area,herm,partner]
  simp [Complex.star_def,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.add_re,
    Complex.sub_im,Complex.add_im];ring
theorem integrated {f g h:Channels} (R:Raw f g h) (B:Boundary f g h) (k:ℝ) (ψ χ:ℝ→ℂ)
    (L:∀x,2*Real.pi*normSq (ψ x)=k*f 0 x) (U:∀x,2*Real.pi*normSq (χ x)=k*f 1 x) (u v:Spin):
    (∫x in (-1:ℝ)..1,(2*Real.pi)*sympTrace (g 0 x) (g 1 x) (ψ x) (χ x) u v)=
    k*(flux h 0-flux h 1)*area u v := by
  have point (x:ℝ):(2*Real.pi)*sympTrace (g 0 x) (g 1 x) (ψ x) (χ x) u v=
      (-2*k*area u v)*flavorDensity f g x:=by
    rw [pulled];unfold flavorDensity;linear_combination -2*g 0 x*area u v*L x+2*g 1 x*area u v*U x
  have T:=(integral_charges R B k).2.2
  unfold symplectic at T
  simp_rw [point];rw [intervalIntegral.integral_const_mul];linear_combination area u v*T
end AdS4CFT3.D4FluxNonuniformFlavorSymplectic
#print axioms AdS4CFT3.D4FluxNonuniformFlavorSymplectic.integrated
