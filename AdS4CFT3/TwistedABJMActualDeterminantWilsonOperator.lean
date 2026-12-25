import AdS4CFT3.TwistedABJMActualDeterminantTorusPopulation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
/-! # Actual determinant Wilson multiplication spectrum

On the genuine finite regular localized Weyl function algebra, the
determinant insertion is literally multiplication by the normalized
Cartan determinant. Its matrix in the point-projector basis is
diagonal: every eigenvalue is a kth root of unity, the operator has
kth power the identity, and its zero-flux genus-one moments are
operator power traces. The characteristic polynomial's root
multiplicities are the actual determinant-sector populations.
This is the localized Wilson operator algebra, not an assertion
about the full microscopic Hilbert-space operator spectrum.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial Matrix
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

def actualDeterminantWilsonMatrix(a:ℂ):
    Matrix (Quotient (activeWeylSetoid N k τ Y)) (Quotient (activeWeylSetoid N k τ Y)) ℂ:=
  Matrix.diagonal (actualNormalizedRelativeDet a)

theorem actual_determinant_wilson_matrix_multiplication
    (ny:∀b,Y b≠0)(B:balanced Y)(a:ℂ)
    (f:Quotient (activeWeylSetoid N k τ Y)→ℂ):
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    (actualDeterminantWilsonMatrix a).mulVec f=fun o=>actualNormalizedRelativeDet a o*f o:=by
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  funext o
  exact Matrix.mulVec_diagonal _ _ _

theorem actual_determinant_wilson_matrix_level_power (A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y):
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    (actualDeterminantWilsonMatrix (N:=N) (k:=k) (τ:=τ) (Y:=Y) a)^k=1:=by
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  rw [actualDeterminantWilsonMatrix,Matrix.diagonal_pow,←Matrix.diagonal_one]
  congr 1
  funext o
  exact actual_normalized_relative_det_root A o

theorem actual_determinant_wilson_matrix_trace_is_torus_moment
    (ny:∀b,Y b≠0)(B:balanced Y)(a:ℂ)(m:ℕ):
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    ((actualDeterminantWilsonMatrix (N:=N) (k:=k) (τ:=τ) (Y:=Y) a)^m).trace=
      actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
        actual_torus_zero_flux_balance ny B H a m:=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  rw [actualDeterminantWilsonMatrix,Matrix.diagonal_pow,Matrix.trace_diagonal]
  unfold actualDeterminantMoment actualAllGenusInsertedIndex
  change (∑o:X,actualNormalizedRelativeDet a o^m)=
    ∑o:X,actualNormalizedRelativeDet a o^m*
      physicalWeylOrbitalWeight 1 (fun _=>0) actual_torus_zero_flux_balance ny B H o
  simp_rw [actual_torus_zero_flux_orbital_weight,mul_one]

theorem actual_determinant_wilson_operator_characteristic(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y):
    letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=Fintype.ofFinite _
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    (actualDeterminantWilsonMatrix (N:=N) (k:=k) (τ:=τ) (Y:=Y) a).charpoly=
      ∏ρ:rootsOfUnity k ℂ,(Polynomial.X-Polynomial.C (ρ.val:ℂ))^
        Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ.val):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let D:X → rootsOfUnity k ℂ:=actualNormalizedRelativeLabel hk A
  rw [actualDeterminantWilsonMatrix,Matrix.charpoly_diagonal]
  change (∏o:X,(Polynomial.X-Polynomial.C (((D o).val):ℂ)))=_
  rw [←Finset.prod_fiberwise' univ D (fun ρ:rootsOfUnity k ℂ=>Polynomial.X-Polynomial.C (ρ.val:ℂ))]
  apply prod_congr rfl
  intro ρ _
  let S:=univ.filter (fun o:X=>D o=ρ)
  change (∏o∈S,(Polynomial.X-Polynomial.C (ρ.val:ℂ)))=_
  let e:S≃ActualRelativeDeterminantSector N k τ Y a ρ.val:=
    {toFun:=fun o=>⟨o.val,(actual_normalized_relative_label_eq_iff hk A o.val ρ).mpr
        (mem_filter.mp o.property).2⟩
     invFun:=fun o=>⟨o.val,mem_filter.mpr ⟨mem_univ _,
        (actual_normalized_relative_label_eq_iff hk A o.val ρ).mp o.property⟩⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  rw [prod_const,←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

#print axioms actual_determinant_wilson_matrix_multiplication
#print axioms actual_determinant_wilson_matrix_level_power
#print axioms actual_determinant_wilson_matrix_trace_is_torus_moment
#print axioms actual_determinant_wilson_operator_characteristic
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
