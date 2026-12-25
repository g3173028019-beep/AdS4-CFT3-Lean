import AdS4CFT3.TwistedABJMCyclicPhysicalJacobian
import AdS4CFT3.TwistedABJMCyclicMatterMeasure
/-! # The exact, zero-safe on-shell ABJM handle of every d-sheet cover
All rank factors, four matter factors, Cartan monomial, vector-Weyl
product, the actual determinant sign and every transverse tangent
determinant are present. Neither equal fugacities nor any large-N
saddle assumption enters. The target is a single *handle*, not the
complete sum over inequivalent vacua. The physical specialization is
the archived genus-three, universal n_a=−1 four-flavor expression, with
the half-fugacity lift product −1 (ΣΔ=2π); the rational identity itself
does not assert that powering Y preserves that logarithmic lift. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Matrix Complex
variable {d:ℕ}[NeZero d]{ω:ℂ}{J:Type*}[Fintype J]

def diagonalRows (k:ℕ)(τ:ℂ)(Y:Flavors)(u v:J→ℂ):(J⊕J)→ℂ:=
  Sum.elim (lowRow k Y u v) (highRow k τ Y u v)
def originalJacobian (k:ℕ)(τ:ℂ)(Y:Flavors)(u v:J→ℂ):Matrix (J⊕J) (J⊕J) ℂ:=
  Matrix.diagonal (diagonalRows k τ Y u v)*originalLogJacobian k Y u v
def handleElement [DecidableEq J](k:ℕ)(τ:ℂ)(Y:Flavors)(u v:J→ℂ):ℂ:=
  (-1:ℂ)^((Fintype.card J)^2)*(originalJacobian k τ Y u v).det^2*
  chiralNumerator Y u v/(fullDenominator u v)^2

theorem original_on_solutions {k:ℕ}{τ:ℂ}{Y:Flavors}{u v:J→ℂ}(S:solutions k τ Y u v):
    originalJacobian k τ Y u v=originalLogJacobian k Y u v:=by
  have f:diagonalRows k τ Y u v=(fun _=>1):=by
    funext i;cases i with
    | inl i=>exact S.1 i
    | inr j=>exact S.2 j
  rw [originalJacobian,f,Matrix.diagonal_one,Matrix.one_mul]

def transverseProduct (ω:ℂ)(κ:ℕ)(Y:Flavors)(u v:J→ℂ):ℂ:=
  ∏s∈univ.erase (0:Fin d),(characterMode ω (sheetEntry ((d*κ:ℕ):ℂ) (physicalSheetEdges ω Y u v)) s).det

theorem original_ordinary_all_sheets (h:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(τ:ℂ)(Y:Flavors)(u v:J→ℂ)
    (nz:∀a,Y a≠0)(R:∀i j,regular (powered d Y) ((v j/u i)^d))
    (S:solutions κ τ (powered d Y) (quotientPoint d u) (quotientPoint d v)):
    (originalJacobian (d*κ) τ Y (spread ω u:J×Fin d→ℂ) (spread ω v)).det=
      (d:ℂ)^(2*Fintype.card J)*(originalJacobian κ τ (powered d Y) (quotientPoint d u) (quotientPoint d v)).det*
        transverseProduct (d:=d) ω κ Y u v:=by
  rw [original_on_solutions ((quotient_bethe_iff h hd _ _ _ _ _).mpr S),original_on_solutions S]
  exact all_fixed_sector_jacobians h hd _ _ _ _ nz R

theorem complete_raw_handle (h:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(τ:ℂ)(Y:Flavors)(u v:J→ℂ)
    (nz:∀a,Y a≠0)(nu:∀i,u i≠0)(nv:∀j,v j≠0)(R:∀i j,regular (powered d Y) ((v j/u i)^d))
    (S:solutions κ τ (powered d Y) (quotientPoint d u) (quotientPoint d v)):
    handleElement (d*κ) τ Y (spread ω u:J×Fin d→ℂ) (spread ω v)=
    (-1:ℂ)^((Fintype.card J*d)^2)*
      ((d:ℂ)^(2*Fintype.card J)*(originalJacobian κ τ (powered d Y) (quotientPoint d u) (quotientPoint d v)).det*
        transverseProduct (d:=d) ω κ Y u v)^2*
      (chiralNumerator (powered d Y) (quotientPoint d u) (quotientPoint d v))^d/
      ((d:ℂ)^(2*(Fintype.card J*d))*(fullDenominator (quotientPoint d u) (quotientPoint d v))^d)^2:=by
  rw [handleElement,original_ordinary_all_sheets h hd κ τ Y u v nz R S,genuine_chiral_product h hd,
    genuine_full_denominator h hd u v nu nv,Fintype.card_prod,Fintype.card_fin]

theorem transverse_singularity_kills_handle (h:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(τ:ℂ)(Y:Flavors)(u v:J→ℂ)
    (nz:∀a,Y a≠0)(nu:∀i,u i≠0)(nv:∀j,v j≠0)(R:∀i j,regular (powered d Y) ((v j/u i)^d))
    (S:solutions κ τ (powered d Y) (quotientPoint d u) (quotientPoint d v))
    (a:Fin d)(na:a≠0)(zero:(characterMode ω (sheetEntry ((d*κ:ℕ):ℂ) (physicalSheetEdges ω Y u v)) a).det=0):
    handleElement (d*κ) τ Y (spread ω u:J×Fin d→ℂ) (spread ω v)=0:=by
  have vanished:transverseProduct (d:=d) ω κ Y u v=0:=by
    apply Finset.prod_eq_zero (mem_erase.mpr ⟨na,mem_univ _⟩) zero
  rw [complete_raw_handle h hd κ τ Y u v nz nu nv R S,vanished];simp

#print axioms complete_raw_handle
#print axioms transverse_singularity_kills_handle
end AdS4CFT3.Twisted.CyclicSector
