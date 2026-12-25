import AdS4CFT3.TwistedABJMSignedWindingNewtonGrade
import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorIndex
/-! # Actual Fourier sector projectors are neutral Wilson polynomials

A determinant Wilson insertion can be reconstructed universally from
the first N upper positive and lower negative winding traces. Crucially,
every monomial has total integer winding zero, not only zero modulo k.
The finite Fourier sectors are therefore produced by neutral physical
Wilson products without an arbitrary interpolation of Bethe vacua.
The only additional physical identity used for projection is D^k=1. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset MvPolynomial
variable {N k:ℕ}{τ a ρ:ℂ}{Y H:Flavors}

abbrev RelativeDetWilsonLabel(N:ℕ):=Sum (Fin N) (Fin N)

def relativeDetWilsonWinding:RelativeDetWilsonLabel N→ℤ:=
  Sum.elim (fun i=> -((i.val:ℤ)+1)) (fun j=>(j.val:ℤ)+1)

def actualRelativeDetWilsonCoordinates(o:Quotient (activeWeylSetoid N k τ Y)):
    RelativeDetWilsonLabel N→ℂ:=
  Sum.elim
    (fun i=>actualOrbitalWilsonTrace false (-((i.val:ℤ)+1)) o)
    (fun j=>actualOrbitalWilsonTrace true ((j.val:ℤ)+1) o)

theorem actual_relative_det_neutral_wilson_polynomial(a:ℂ):
    ∃P:MvPolynomial (RelativeDetWilsonLabel N) ℂ,
      P.IsWeightedHomogeneous relativeDetWilsonWinding (0:ℤ) ∧
        ∀o:Quotient (activeWeylSetoid N k τ Y),
          MvPolynomial.eval (actualRelativeDetWilsonCoordinates o) P=actualNormalizedRelativeDet a o:=by
  obtain ⟨L,gradeL,EL⟩:=signed_winding_newton_grade (N:=N) relativeDetWilsonWinding Sum.inl (-1)
    (by intro i;simp [relativeDetWilsonWinding]) N le_rfl
  obtain ⟨U,gradeU,EU⟩:=signed_winding_newton_grade (N:=N) relativeDetWilsonWinding Sum.inr 1
    (by intro i;simp [relativeDetWilsonWinding]) N le_rfl
  refine ⟨C (a^N)*(U*L),?_,?_⟩
  · apply MvPolynomial.IsWeightedHomogeneous.C_mul
    convert gradeU.mul gradeL using 1
    ring
  · intro o
    refine Quotient.inductionOn o ?_
    intro z
    let q:=lowerTuple z.val
    let y:=upperTuple z.val
    let v:=actualRelativeDetWilsonCoordinates
      (Quotient.mk (activeWeylSetoid N k τ Y) z)
    have VL:∀i:Fin N,v (Sum.inl i)=cartanPositivePowerTrace (fun j=> (q j)⁻¹) (i.val+1):=by
      intro i
      change actualRootLowerWilson (-((i.val:ℤ)+1)) z.val=_
      unfold actualRootLowerWilson cartanPositivePowerTrace
      apply sum_congr rfl
      intro j _
      change q j^(-((i.val:ℤ)+1))=((q j)⁻¹)^(i.val+1)
      rw [zpow_neg,←Int.natCast_succ,zpow_natCast,inv_pow]
    have VU:∀i:Fin N,v (Sum.inr i)=cartanPositivePowerTrace y (i.val+1):=by
      intro i
      change actualRootUpperWilson ((i.val:ℤ)+1) z.val=_
      unfold actualRootUpperWilson cartanPositivePowerTrace
      apply sum_congr rfl
      intro j _
      change y j^((i.val:ℤ)+1)=y j^(i.val+1)
      rw [←Int.natCast_succ,zpow_natCast]
    change MvPolynomial.eval v (C (a^N)*(U*L))=
      a^N*((∏j:Fin N,y j)/(∏i:Fin N,q i))
    rw [map_mul,eval_C,map_mul,EU y v VU,EL (fun j=>(q j)⁻¹) v VL,
      cartanExterior_top,cartanExterior_top,div_eq_mul_inv,prod_inv_distrib]

/-- Exact sector projector polynomial in genuine signed windings.
Each support monomial is neutral as an integer, before reducing
the charge by the level. -/
theorem actual_relative_det_sector_neutral_wilson_polynomial(hk:0<k)(A:a^k=τ)(R:ρ^k=1):
    ∃Q:MvPolynomial (RelativeDetWilsonLabel N) ℂ,
      Q.IsWeightedHomogeneous relativeDetWilsonWinding (0:ℤ) ∧
      ∀o:Quotient (activeWeylSetoid N k τ Y),
        MvPolynomial.eval (actualRelativeDetWilsonCoordinates o) Q=
          if actualNormalizedRelativeDet a o=ρ then 1 else 0:=by
  obtain ⟨P,G,E⟩:=actual_relative_det_neutral_wilson_polynomial (N:=N) (k:=k) (τ:=τ) (Y:=Y) a
  refine ⟨C ((k:ℂ)⁻¹)*(∑m∈range k,C (ρ⁻¹^m)*P^m),?_,?_⟩
  · apply MvPolynomial.IsWeightedHomogeneous.C_mul
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro m _
    have h:=G.pow m
    rw [nsmul_zero] at h
    exact h.C_mul _
  · intro o
    rw [map_mul,eval_C,map_sum]
    simp_rw [map_mul,eval_C,map_pow,E]
    rw [←actual_determinant_fourier_indicator hk (actual_normalized_relative_det_root A o) R]
    rw [div_eq_mul_inv,mul_comm]
    congr 1
    apply sum_congr rfl
    intro m _
    rw [div_pow,div_eq_mul_inv,inv_pow,mul_comm]

#print axioms actual_relative_det_neutral_wilson_polynomial
#print axioms actual_relative_det_sector_neutral_wilson_polynomial
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
