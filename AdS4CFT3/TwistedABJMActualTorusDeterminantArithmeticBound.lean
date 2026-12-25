import AdS4CFT3.TwistedABJMActualTorusDeterminantCyclotomic
import AdS4CFT3.TwistedABJMCyclotomicIntegerNormCore
/-! # Arithmetic lower bound on a nonzero genuine torus determinant moment

The actual zero-flux torus Fourier channels are character sums with
integer population coefficients. If one is nonzero, the product
over its primitive-root conjugates is a nonzero integer. Each
conjugate is itself an actual torus determinant moment bounded by
the original active population V, and there are at most k of them.
Therefore 1 ≤ |M_m| V^k. In particular a nonzero counting-torus
Fourier channel cannot be arbitrarily smaller than all of its
integer population coefficients. This relies on the exact torus
counting weight=1 and does not apply to generic genus or magnetic
flux signed weights.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ a ζ:ℂ}{Y H:Flavors}

def actualTorusIntegerPopulationPolynomial(N k:ℕ)(τ:ℂ)(Y:Flavors)(a ζ:ℂ):Polynomial ℤ:=
  ∑j∈range k,C (Nat.card (ActualRelativeDeterminantSector N k τ Y a (ζ^j)):ℤ)*X^j

theorem actual_torus_integer_population_eval(r:ℂ):
    Polynomial.aeval r (actualTorusIntegerPopulationPolynomial N k τ Y a ζ)=
      Polynomial.aeval r (actualTorusPopulationPolynomial N k τ Y a ζ):=by
  unfold actualTorusIntegerPopulationPolynomial actualTorusPopulationPolynomial
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  simp only [map_mul,map_pow,aeval_C,aeval_X,map_natCast]

theorem actual_torus_determinant_moment_norm_upper(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(m:ℕ):
    ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
      actual_torus_zero_flux_balance ny B H a m‖≤(actualActiveOrbitCard N k τ Y:ℝ):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  unfold actualDeterminantMoment actualAllGenusInsertedIndex
  change ‖∑o:X,actualNormalizedRelativeDet a o^m*
    physicalWeylOrbitalWeight 1 (fun _=>0) actual_torus_zero_flux_balance ny B H o‖≤_
  simp_rw [actual_torus_zero_flux_orbital_weight,mul_one]
  calc
    _≤∑o:X,‖actualNormalizedRelativeDet a o^m‖:=norm_sum_le _ _
    _=_:=by
      simp_rw [norm_pow,actual_normalized_relative_det_norm hk A,one_pow]
      unfold actualActiveOrbitCard
      change (∑_o:X,(1:ℝ))=Nat.card X
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]

theorem actual_torus_determinant_moment_arithmetic_lower(hk:0<k)(P:IsPrimitiveRoot ζ k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y){m d:ℕ}(hd:0<d)(R:IsPrimitiveRoot (ζ^m) d)
    (nonzero:actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
      actual_torus_zero_flux_balance ny B H a m≠0):
    1≤‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
      actual_torus_zero_flux_balance ny B H a m‖*(actualActiveOrbitCard N k τ Y:ℝ)^k:=by
  let V:ℝ:=actualActiveOrbitCard N k τ Y
  let M(l:ℕ):ℂ:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
    actual_torus_zero_flux_balance ny B H a l
  let s:=primitiveRoots d ℂ
  let p:=actualTorusIntegerPopulationPolynomial N k τ Y a ζ
  let I(z:ℂ):ℂ:=Polynomial.aeval z p
  let z₀:=ζ^m
  have dk:d∣k:=R.dvd_of_pow_eq_one k (by rw [←pow_mul,Nat.mul_comm m k,pow_mul,P.pow_eq_one,one_pow])
  have dk_le:d≤k:=Nat.le_of_dvd hk dk
  have zmem:z₀∈s:=(mem_primitiveRoots hd).mpr R
  have upper(l:ℕ):‖M l‖≤V:=actual_torus_determinant_moment_norm_upper hk A ny B l
  have V1:1≤V:=by
    have Vpos:0<V:=(norm_pos_iff.mpr nonzero).trans_le (upper m)
    change (0:ℝ)<(actualActiveOrbitCard N k τ Y:ℝ) at Vpos
    have C:0<actualActiveOrbitCard N k τ Y:=by exact_mod_cast Vpos
    change (1:ℝ)≤(actualActiveOrbitCard N k τ Y:ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr C.ne')
  have read(l:ℕ):I (ζ^l)=M l:=by
    unfold I p M
    rw [actual_torus_integer_population_eval,←actual_torus_det_moment_population_polynomial hk P A ny B l]
  have all_nonzero(z:ℂ)(hz:z∈s):I z≠0:=by
    intro E
    have Z:IsPrimitiveRoot z d:=(mem_primitiveRoots hd).mp hz
    have root:Polynomial.aeval z (actualTorusPopulationPolynomial N k τ Y a ζ)=0:=by
      rw [←actual_torus_integer_population_eval]
      exact E
    have F:cyclotomic d ℚ∣actualTorusPopulationPolynomial N k τ Y a ζ:=by
      rw [cyclotomic_eq_minpoly_rat Z hd]
      exact minpoly.dvd ℚ z root
    exact nonzero ((actual_torus_det_moment_zero_iff_cyclotomic hk P A ny B hd R).mpr F)
  have all_upper(z:ℂ)(hz:z∈s):‖I z‖≤V:=by
    have Z:IsPrimitiveRoot z d:=(mem_primitiveRoots hd).mp hz
    obtain ⟨l,E⟩:=dk
    have zk:z^k=1:=by rw [E,pow_mul,Z.pow_eq_one,one_pow]
    letI:NeZero k:=⟨hk.ne'⟩
    obtain ⟨j,_,J⟩:=P.eq_pow_of_pow_eq_one zk
    rw [←J,read]
    exact upper j
  have lower:1≤∏z∈s,‖I z‖:=
    cyclotomic_integer_evaluation_product_norm_lower d hd p all_nonzero
  rw [←prod_erase_mul _ (f:=fun z=>‖I z‖) zmem] at lower
  have C:(s.erase z₀).card≤k:=by
    calc
      _≤s.card:=card_le_card (erase_subset _ _)
      _=Nat.totient d:=R.card_primitiveRoots
      _≤d:=Nat.totient_le d
      _≤k:=dk_le
  have F:(∏z∈s.erase z₀,‖I z‖)≤V^k:=by
    calc
      _≤∏_z∈s.erase z₀,V:=prod_le_prod₀
        (fun z _=>norm_nonneg _) (fun z hz=>all_upper z (mem_of_mem_erase hz))
      _=V^(s.erase z₀).card:=by rw [prod_const]
      _≤_:=pow_le_pow_right₀ V1 C
  change 1≤‖M m‖*V^k
  rw [←read m,←show z₀=ζ^m from rfl]
  calc
    1≤(∏z∈s.erase z₀,‖I z‖)*‖I z₀‖:=lower
    _≤V^k*‖I z₀‖:=mul_le_mul_of_nonneg_right F (norm_nonneg _)
    _=_:=mul_comm _ _

#print axioms actual_torus_determinant_moment_arithmetic_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
