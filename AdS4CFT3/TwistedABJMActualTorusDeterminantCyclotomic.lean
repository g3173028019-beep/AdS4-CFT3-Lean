import AdS4CFT3.TwistedABJMActualDeterminantTorusLoopReadout
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
/-! # Cyclotomic constraints on genuine torus determinant populations

The zero-magnetic-flux genus-one determinant spectrum consists of
actual integer sector multiplicities. Its moments are evaluations
of one rational (indeed integral-coefficient) population polynomial
at powers of a chosen primitive level root. The vanishing of a given
moment is exactly divisibility by the cyclotomic polynomial of that
power's order. In particular all primitive Fourier channel vanishings
agree, without any numerical phase tolerance. This is specific to the
counting torus trace; arbitrary genus/flux complex weights are not
assumed rational.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ a ζ:ℂ}{Y H:Flavors}

def actualTorusPopulationPolynomial(N k:ℕ)(τ:ℂ)(Y:Flavors)(a ζ:ℂ):Polynomial ℚ:=
  ∑j∈range k,C ((Nat.card (ActualRelativeDeterminantSector N k τ Y a (ζ^j)):ℕ):ℚ)*X^j

def actualDeterminantPrimitiveRootEquiv(hk:0<k)(P:IsPrimitiveRoot ζ k):
    Fin k ≃ rootsOfUnity k ℂ:=by
  let b:rootsOfUnity k ℂ:=⟨Units.mk0 ζ (P.ne_zero hk.ne'),(mem_rootsOfUnity' k _).mpr P.pow_eq_one⟩
  refine Equiv.ofBijective (fun i:Fin k=>b^i.val) ⟨?_,?_⟩
  · intro i j E
    apply Fin.ext
    apply P.pow_inj i.isLt j.isLt
    have F:=congrArg (fun r:rootsOfUnity k ℂ=>(r.val:ℂ)) E
    simpa only [Subgroup.coe_pow,Units.val_pow_eq_pow_val,b,Units.val_mk0] using F
  · intro ρ
    letI:NeZero k:=⟨hk.ne'⟩
    obtain ⟨m,hm,E⟩:=P.eq_pow_of_pow_eq_one (actual_center_root_phase ρ)
    refine ⟨⟨m,hm⟩,?_⟩
    apply Subtype.ext
    apply Units.ext
    simpa only [Subgroup.coe_pow,Units.val_pow_eq_pow_val,b,Units.val_mk0] using E

theorem actual_determinant_primitive_root_equiv_val(hk:0<k)(P:IsPrimitiveRoot ζ k)(i:Fin k):
    ((actualDeterminantPrimitiveRootEquiv hk P i).val:ℂ)=ζ^i.val:=by
  rfl

theorem actual_torus_det_moment_population_polynomial(hk:0<k)(P:IsPrimitiveRoot ζ k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(m:ℕ):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
        actual_torus_zero_flux_balance ny B H a m=
      Polynomial.aeval (ζ^m) (actualTorusPopulationPolynomial N k τ Y a ζ):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  have Z(ρ:rootsOfUnity k ℂ):
      actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
        actual_torus_zero_flux_balance ny B H a ρ.val=
          (Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ.val):ℂ):=
    actual_torus_determinant_sector_is_population ny B a _
  rw [actual_determinant_moment_sector_decomposition hk A ny B]
  simp_rw [Z]
  calc
    _=∑i:Fin k,((actualDeterminantPrimitiveRootEquiv hk P i).val:ℂ)^m*
        (Nat.card (ActualRelativeDeterminantSector N k τ Y a
            (actualDeterminantPrimitiveRootEquiv hk P i).val):ℂ):=
      (Equiv.sum_comp (actualDeterminantPrimitiveRootEquiv hk P) _).symm
    _=_:=by
      simp_rw [actual_determinant_primitive_root_equiv_val hk P]
      rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>(ζ^j)^m*
        (Nat.card (ActualRelativeDeterminantSector N k τ Y a (ζ^j)):ℂ))]
      unfold actualTorusPopulationPolynomial
      rw [map_sum]
      apply sum_congr rfl
      intro j _
      rw [map_mul,map_pow,aeval_C,aeval_X,map_natCast]
      rw [←pow_mul,←pow_mul,Nat.mul_comm j m,mul_comm]

theorem actual_torus_det_moment_zero_iff_cyclotomic(hk:0<k)(P:IsPrimitiveRoot ζ k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y){m d:ℕ}(hd:0<d)(R:IsPrimitiveRoot (ζ^m) d):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
        actual_torus_zero_flux_balance ny B H a m=0↔
      cyclotomic d ℚ∣actualTorusPopulationPolynomial N k τ Y a ζ:=by
  rw [actual_torus_det_moment_population_polynomial hk P A ny B m,
    cyclotomic_eq_minpoly_rat R hd]
  constructor
  · intro E
    exact minpoly.dvd ℚ (ζ^m) E
  · rintro ⟨q,E⟩
    rw [E,map_mul,minpoly.aeval,zero_mul]

theorem actual_torus_primitive_det_moments_vanish_together(hk:0<k)(P:IsPrimitiveRoot ζ k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y){m l:ℕ}(M:Nat.Coprime m k)(L:Nat.Coprime l k):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
        actual_torus_zero_flux_balance ny B H a m=0↔
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
        actual_torus_zero_flux_balance ny B H a l=0:=by
  rw [actual_torus_det_moment_zero_iff_cyclotomic hk P A ny B hk (P.pow_of_coprime m M),
    actual_torus_det_moment_zero_iff_cyclotomic hk P A ny B hk (P.pow_of_coprime l L)]

#print axioms actual_torus_det_moment_zero_iff_cyclotomic
#print axioms actual_torus_primitive_det_moments_vanish_together
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
