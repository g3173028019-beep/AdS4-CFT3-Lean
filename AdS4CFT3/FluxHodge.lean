import AdS4CFT3.FreundRubin
import Mathlib.Data.Set.PowersetCard

/-! # Hodge star on covariant 4-forms in a Lorentzian (4,7) product coframe
The stored components of a covariant form are indexed by increasing sets of
indices. Orientation: ordered (z,t,x,y) followed by the oriented sphere coordinates,
with exactly the t direction timelike. Thus vol₁₁ = vol₄ ∧ vol₇ and ⋆vol₄ = -vol₇.
This convention is separated from the choice of sign for electric charge.
-/
noncomputable section
namespace AdS4CFT3.FluxHodge
abbrev Ix := Fin 11
abbrev Ind (p : ℕ) := Set.powersetCard Ix p
abbrev Coeff (p : ℕ) := Ind p → ℝ

def complement : Ind 4 ≃ Ind 7 := Set.powersetCard.compl (by decide : 7+4=Fintype.card Ix)

def extIndices : Ind 4 := ⟨{0,1,2,3}, by change ({0,1,2,3} : Finset Ix).card = 4; decide⟩
def intIndices : Ind 7 := complement extIndices

/-- Number of inversions of (I in ascending order, Iᶜ in ascending order). -/
def crossing {p} (I : Ind p) : ℕ := (Finset.univ.filter
    (fun t : Ix × Ix => t.1 ∉ I.val ∧ t.2 ∈ I.val ∧ t.1 < t.2)).card

def shuffleSign {p} (I : Ind p) : ℝ := (-1 : ℝ) ^ crossing I

theorem shuffleSign_square {p} (I : Ind p) : shuffleSign I * shuffleSign I = 1 := by
  simp only [shuffleSign,← mul_pow]; norm_num

theorem shuffleSign_ext : shuffleSign extIndices = 1 := by
  have h : crossing extIndices = 0 := by decide
  simp [shuffleSign,h]

/-- Metric diag(A²,−A²,A²,A²,B²,…,B²) in a positive coordinate coframe. -/
def covMetric (A B : ℝ) (i : Ix) : ℝ :=
  if i.val < 4 then (if i=1 then -(A^2) else A^2) else B^2

def cotMetric {p} (A B : ℝ) (I : Ind p) : ℝ := ∏ i ∈ I.val, (covMetric A B i)⁻¹

def density (A B : ℝ) : ℝ := A^4*B^7

/-- This is genuinely the oriented density for positive A,B: its square
is the minus determinant of the diagonal metric. -/
theorem density_squared (A B : ℝ) :
    density A B ^ 2 = -(∏ i : Ix, covMetric A B i) := by
  unfold density
  simp [covMetric,Fin.prod_univ_succ]
  ring

theorem cotMetric_ext (A B : ℝ) : cotMetric A B extIndices = -(A^8)⁻¹ := by
  simp [cotMetric,covMetric,extIndices]
  ring

/-- Coefficient of dx⁰∧…∧dx¹⁰ in the wedge product, with the actual signed
shuffle dictated by the input subsets. -/
def wedgeTop (α : Coeff 4) (β : Coeff 7) : ℝ :=
  ∑ I : Ind 4, shuffleSign I * α I * β (complement I)

def pairing (A B : ℝ) (α β : Coeff 4) : ℝ :=
  ∑ I : Ind 4, cotMetric A B I * α I * β I

/-- Hodge star defined using the *inverse* metric on covectors. -/
def star (A B : ℝ) (α : Coeff 4) (J : Ind 7) : ℝ :=
  let I := complement.symm J
  shuffleSign I * density A B * cotMetric A B I * α I

/-- Defining equation β ∧ ⋆α = ⟨β,α⟩ vol in the full coframe, for all β. -/
theorem star_wedge (A B : ℝ) (α β : Coeff 4) :
    wedgeTop β (star A B α) = pairing A B β α * density A B := by
  simp only [wedgeTop,star,pairing,Equiv.symm_apply_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro I _
  calc
    _ = (shuffleSign I * shuffleSign I) * (cotMetric A B I * β I * α I) * density A B := by ring
    _ = _ := by rw [shuffleSign_square,one_mul]

def electricCoeff (f A : ℝ) (I : Ind 4) : ℝ := if I=extIndices then f*A^4 else 0
def magneticCoeff (f B : ℝ) (J : Ind 7) : ℝ := if J=intIndices then f*B^7 else 0

/-- ⋆(f vol₄) = −f vol₇, including both conformal metric factors. -/
theorem star_electric (A B f : ℝ) (hA : A ≠ 0) :
    star A B (electricCoeff f A) = magneticCoeff (-f) B := by
  funext J
  by_cases hh : J = intIndices
  · subst J
    simp only [star,intIndices,Equiv.symm_apply_apply,shuffleSign_ext,one_mul,cotMetric_ext,
      electricCoeff,magneticCoeff,ite_true,eq_self,density]
    field_simp
  · have h' : complement.symm J ≠ extIndices := by
      intro h; exact hh ((Equiv.symm_apply_eq complement).mp h)
    simp [star,electricCoeff,magneticCoeff,hh,h']

end AdS4CFT3.FluxHodge
