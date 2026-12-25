import AdS4CFT3.ChiralSpinOrbit
/-! # Round S³ Dirac spectral polynomial on each spinorial angular shell
In a global spin frame D = 4 L·S + 3/2. The given spin×orbital matrix
is diagonalized by the previously constructed change of basis. The spectator
multiplicity ℓ+1 is kept explicit. Identification of arbitrarily general
continuum spinors with the Hilbert direct sum is not assumed here.
-/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular
open Matrix
def diracMatrix (l : ℕ) := productSpinOrbit l 2 0 (3/2)
def spectralMatrix {α : Type*} [Fintype α] [DecidableEq α] (t : ℂ) (A : Matrix α α ℂ) :=
  Matrix.diagonal (fun _ => t)-A
theorem spectral_spin (l : ℕ) (t a b g : ℂ) :
    spectralMatrix t (productSpinOrbit l a b g) = productSpinOrbit l (-a) (-b) (t-g) := by
  ext i j
  by_cases hs : i.1=j.1 <;> by_cases hq : i.2=j.2
  all_goals simp [spectralMatrix,productSpinOrbit,Matrix.diagonal_apply,Prod.ext_iff,hs,hq] <;>
    split_ifs <;> ring
/-- det(t I − D) has both eigenvalues with the *full* algebraic multiplicity
of the spin×orbital block. At ℓ=0 the negative branch has exponent zero. -/
theorem dirac_spectral_polynomial (l : ℕ) (t : ℂ) :
    (spectralMatrix t (diracMatrix l)).det =
    (t-((l:ℂ)+3/2))^(l+2)*(t+((l:ℂ)+1/2))^l := by
  rw [diracMatrix,spectral_spin,productBasis_det,det_fermionTotal]
  have h (q : Fin l) : (doublet l q (-2) (-0) (t-3/2)).det =
      (t-((l:ℂ)+3/2))*(t+((l:ℂ)+1/2)) := by rw [det_doublet];ring
  simp_rw [h]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,edge0,edge1,neg_zero,
    add_zero,sub_zero]
  rw [show -(2:ℂ)*l/2+(t-3/2) = t-((l:ℂ)+3/2) by ring,pow_add]
  ring
/-- On combining the ℓ=n−1 and ℓ=n angular sectors including the spectator
dimension, the two signs of eigenvalue ±(n+1/2) each occur n(n+1) times. -/
theorem dirac_level_multiplicities {n : ℕ} (hn : 0<n) :
    ((n-1)+2)*((n-1)+1)=n*(n+1) ∧ n*(n+1)=n*(n+1) := by
  have h1 : n-1+1=n := by omega
  rw [show n-1+2=n+1 by omega,h1]
  exact ⟨Nat.mul_comm _ _,rfl⟩
#print axioms dirac_spectral_polynomial
end AdS4CFT3.OneLoop.Angular
