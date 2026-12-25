import AdS4CFT3.TwistedABJMCyclicOnShellHandle
/-! # The physical determinant in each one-color Fourier block, for any d
For one orbit at each node the full d-sheet tangent matrix has only
2×2 color modes. Their diagonals use the same charge sum S, but their
off-diagonal blocks use opposite orientations, giving
k²−S²+G_s G_{−s}. The last two terms cancel *only* in the neutral
mode. This is why using the quotient Jacobian alone is incorrect.
The edge function in the final theorem is the actual four-chiral
ABJM derivative evaluated around the entire sheet orbit. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Matrix Complex
variable {d:ℕ}[NeZero d]

private def nodePair:Fin 2≃Fin 1⊕Fin 1:=(@finSumFinEquiv 1 1).symm
private theorem leftNode:nodePair 0=Sum.inl 0:=by decide
private theorem rightNode:nodePair 1=Sum.inr 0:=by decide

def orbitMean (g:Fin d→ℂ):ℂ:=∑t,g t
def upperFrequency (ω:ℂ)(g:Fin d→ℂ)(s:Fin d):ℂ:=∑t,g t*charValue ω t s
def lowerFrequency (ω:ℂ)(g:Fin d→ℂ)(s:Fin d):ℂ:=∑t,g (-t)*charValue ω t s
def abelianSheetSlope (ω:ℂ)(Y:Flavors)(r:ℂ)(s:Fin d):ℂ:=tangentEdge Y (sheet ω s r)
def pairMode (k ω:ℂ)(g:Fin d→ℂ)(s:Fin d):ℂ:=
  k^2-(orbitMean g)^2+upperFrequency ω g s*lowerFrequency ω g s

theorem original_two_by_two_mode (k ω:ℂ)(g:Fin d→ℂ)(s:Fin d):
    (characterMode ω (sheetEntry k (fun t (_ _:Fin 1)=>g t)) s).det=pairMode k ω g s:=by
  let M:=characterMode ω (sheetEntry k (fun t (_ _:Fin 1)=>g t)) s
  rw [←Matrix.det_submatrix_equiv_self nodePair M,Matrix.det_fin_two]
  simp only [M,Matrix.submatrix_apply,leftNode,rightNode,characterMode,Matrix.of_apply,sheetEntry,
    eq_self,and_true,Fin.sum_univ_one]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true,charValue,Fin.val_zero,
    pow_zero,one_pow,mul_one,neg_mul,sum_neg_distrib,pairMode,orbitMean,upperFrequency,lowerFrequency]
  ring

theorem neutral_color_jacobian (k:ℂ)(Y:Flavors)(x y:Fin 1→ℂ):
    (originalLogJacobian k Y x y).det=k^2:=by
  rw [←Matrix.det_submatrix_equiv_self nodePair (originalLogJacobian k Y x y),Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply,leftNode,rightNode,originalLogJacobian,Matrix.of_apply,edgeJacobian,
    Fin.sum_univ_one,ite_true,eq_self];ring

private def spectralModeProduct {J:Type}[Fintype J](D:DecidableEq J)(ω k:ℂ)(F:Fin d→J→J→ℂ):ℂ:=
  ∏s∈univ.erase (0:Fin d),@Matrix.det (J⊕J) (@instDecidableEqSum J J D D) _ ℂ _
    (characterMode ω (sheetEntry k F) s)

private theorem transverse_det_any_choice {J:Type}[Fintype J](D:DecidableEq J)
    (ω:ℂ)(κ:ℕ)(Y:Flavors)(x y:J→ℂ):
    transverseProduct (d:=d) ω κ Y x y=
      spectralModeProduct (d:=d) D ω ((d*κ:ℕ):ℂ) (physicalSheetEdges ω Y x y):=by
  let old : DecidableEq J:=fun a b=>Classical.propDecidable (a=b)
  have E:transverseProduct (d:=d) ω κ Y x y=
      spectralModeProduct (d:=d) old ω ((d*κ:ℕ):ℂ) (physicalSheetEdges ω Y x y):=rfl
  exact E.trans (congrArg (fun D=>spectralModeProduct (d:=d) D ω ((d*κ:ℕ):ℂ) (physicalSheetEdges (d:=d) ω Y x y))
    (Subsingleton.elim old D))

private theorem pair_mode_product (k ω:ℂ)(g:Fin d→ℂ):
    spectralModeProduct (instDecidableEqFin 1) ω k (fun t (_ _:Fin 1)=>g t)=
      ∏s∈univ.erase (0:Fin d),pairMode k ω g s:=by
  exact Finset.prod_congr rfl (fun s _=>original_two_by_two_mode k ω g s)

theorem full_one_color_transverse (ω:ℂ)(κ:ℕ)(Y:Flavors)(x y:Fin 1→ℂ):
    transverseProduct (d:=d) ω κ Y x y=
      ∏s∈univ.erase (0:Fin d),pairMode ((d*κ:ℕ):ℂ) ω (abelianSheetSlope ω Y (y 0/x 0)) s:=by
  have edges:physicalSheetEdges (d:=d) ω Y x y=
      (fun t (_ _:Fin 1)=>abelianSheetSlope ω Y (y 0/x 0) t):=by
    funext t i j;have a:i=0:=Subsingleton.elim _ _;have b:j=0:=Subsingleton.elim _ _;rw [a,b];rfl
  have E:=transverse_det_any_choice (d:=d) (instDecidableEqFin 1) ω κ Y x y
  rw [edges] at E
  exact E.trans (pair_mode_product _ _ _)

theorem correct_neutral_character (k ω:ℂ)(g:Fin d→ℂ):pairMode k ω g 0=k^2:=by
  have flip:(∑t:Fin d,g (-t))=∑t:Fin d,g t:=Equiv.sum_comp (Equiv.neg (Fin d)) g
  simp only [pairMode,upperFrequency,lowerFrequency,charValue,Fin.val_zero,pow_zero,mul_one,flip,orbitMean];ring

theorem chiral_ratio_one_color (Y:Flavors)(x y:ℂ)(nz:x≠0):
    fourChirals Y x y=x^4*((y/x-Y 0)*(y/x-Y 1)*(1-Y 2*(y/x))*(1-Y 3*(y/x))):=by
  unfold fourChirals;field_simp [nz] <;>ring

theorem simple_cartan_den (x y:Fin 1→ℂ):fullDenominator x y=x 0*y 0:=by
  simp [fullDenominator,cartanWeight,vectorWeyl,vectorEntry,Fin.prod_univ_one]

theorem regular_relative_denominator (Y:Flavors)(x y:ℂ)(nx:x≠0)(ny:y≠0):
    fourChirals Y x y/(x*y)^2=
      ((y/x-Y 0)*(y/x-Y 1)*(1-Y 2*(y/x))*(1-Y 3*(y/x)))/(y/x)^2:=by
  rw [chiral_ratio_one_color Y x y nx];field_simp [nx,ny] <;>ring

#print axioms original_two_by_two_mode
#print axioms full_one_color_transverse
end AdS4CFT3.Twisted.CyclicSector
