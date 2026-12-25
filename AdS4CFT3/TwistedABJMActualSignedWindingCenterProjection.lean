import AdS4CFT3.TwistedABJMActualRelativeDeterminantWilsonGrade
/-! # Exact center averaging projects the signed winding grading

For the original ABJM Cartan Wilson traces, center action multiplies
each trace by its signed winding character. Averaging over the level-k
center removes precisely the monomials with total integer winding not
divisible by k. The remaining finite polynomial evaluates to the
actual center-average of the original observable. This statement is
before the signed physical orbital sum and uses no assumption about
individual weight signs or cancellation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset MvPolynomial
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

theorem actual_signed_winding_coordinate_charge (b:rootsOfUnity k ℂ)
    (o:Quotient (activeWeylSetoid N k τ Y))(i:RelativeDetWilsonLabel N):
    actualRelativeDetWilsonCoordinates (b•o) i=(b.val:ℂ)^(relativeDetWilsonWinding i)*
      actualRelativeDetWilsonCoordinates o i:=by
  cases i with
  | inl i=>exact actual_orbital_wilson_trace_charge false (-((i.val:ℤ)+1)) b o
  | inr i=>exact actual_orbital_wilson_trace_charge true ((i.val:ℤ)+1) b o

theorem signed_center_character_sum (hk:0<k)(q:ℤ):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    (∑b:rootsOfUnity k ℂ,(b.val:ℂ)^q)=if (k:ℤ)∣q then (k:ℂ) else 0:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  by_cases D:(k:ℤ)∣q
  · obtain ⟨m,hm⟩:=D
    have F(b:rootsOfUnity k ℂ):(b.val:ℂ)^q=1:=by
      rw [hm,zpow_mul,zpow_natCast,actual_center_root_phase,one_zpow]
    rw [if_pos ⟨m,hm⟩]
    simp_rw [F]
    rw [sum_const,card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity,nsmul_eq_mul,mul_one]
  · rw [if_neg D]
    let c:=actualPrimitiveCenter k hk
    let S:=∑b:rootsOfUnity k ℂ,(b.val:ℂ)^q
    have P:(c.val:ℂ)^q≠1:=fun E=>D (((Complex.isPrimitiveRoot_exp k hk.ne').zpow_eq_one_iff_dvd q).mp E)
    have E:S=(c.val:ℂ)^q*S:=by
      calc
        _=∑b:rootsOfUnity k ℂ,((c*b).val:ℂ)^q:=by
          exact (Equiv.sum_comp (Equiv.mulLeft c) (fun b:rootsOfUnity k ℂ=>(b.val:ℂ)^q)).symm
        _=_:=by simp only [Subgroup.coe_mul,Units.val_mul,mul_zpow,mul_sum,S]
    have F:((c.val:ℂ)^q-1)*S=0:=by linear_combination -E
    exact (mul_eq_zero.mp F).resolve_left (sub_ne_zero.mpr P)

def signedWindingMonomialCharge(d:RelativeDetWilsonLabel N→₀ℕ):ℤ:=
  Finsupp.weight relativeDetWilsonWinding d

theorem signed_winding_monomial_center_factor (b:rootsOfUnity k ℂ)
    (o:Quotient (activeWeylSetoid N k τ Y))(d:RelativeDetWilsonLabel N→₀ℕ):
    (∏i∈d.support,actualRelativeDetWilsonCoordinates (b•o) i^d i)=
      (b.val:ℂ)^signedWindingMonomialCharge d*
        (∏i∈d.support,actualRelativeDetWilsonCoordinates o i^d i):=by
  have nz:(b.val:ℂ)≠0:=Units.ne_zero b.val
  simp_rw [actual_signed_winding_coordinate_charge,mul_pow]
  rw [prod_mul_distrib]
  congr 1
  unfold signedWindingMonomialCharge
  rw [Finsupp.weight_apply,Finsupp.sum]
  have H(s:Finset (RelativeDetWilsonLabel N)):
      (∏i∈s,((b.val:ℂ)^relativeDetWilsonWinding i)^d i)=
        (b.val:ℂ)^(∑i∈s,d i•relativeDetWilsonWinding i):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s ni ih=>
      rw [prod_insert ni,ih,sum_insert ni,zpow_add₀ nz,nsmul_eq_mul,
        Int.mul_comm,zpow_mul,zpow_natCast]
  exact H _

def actualSignedTraceCenterProjection(k:ℕ)(P:MvPolynomial (RelativeDetWilsonLabel N) ℂ):
    MvPolynomial (RelativeDetWilsonLabel N) ℂ:=
  ∑d∈P.support.filter (fun d=>(k:ℤ)∣signedWindingMonomialCharge d),
    MvPolynomial.monomial d (P.coeff d)

theorem actual_projected_signed_trace_neutral (P:MvPolynomial (RelativeDetWilsonLabel N) ℂ)
    {d:RelativeDetWilsonLabel N→₀ℕ}(D:¬(k:ℤ)∣signedWindingMonomialCharge d):
    (actualSignedTraceCenterProjection k P).coeff d=0:=by
  unfold actualSignedTraceCenterProjection
  rw [coeff_sum]
  apply sum_eq_zero
  intro e he
  have E:e≠d:=fun H=>D (H ▸ (mem_filter.mp he).2)
  simp [coeff_monomial,E,Ne.symm E]

theorem actual_signed_trace_center_projection_eval(hk:0<k)
    (P:MvPolynomial (RelativeDetWilsonLabel N) ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    MvPolynomial.eval (actualRelativeDetWilsonCoordinates o) (actualSignedTraceCenterProjection k P)=
      (∑b:rootsOfUnity k ℂ,MvPolynomial.eval (actualRelativeDetWilsonCoordinates (b•o)) P)/(k:ℂ):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let v:=actualRelativeDetWilsonCoordinates o
  unfold actualSignedTraceCenterProjection
  rw [map_sum]
  simp_rw [MvPolynomial.eval_monomial]
  rw [sum_filter]
  symm
  calc
    _=(∑b:rootsOfUnity k ℂ,∑d∈P.support,(b.val:ℂ)^signedWindingMonomialCharge d*
         (P.coeff d*∏i∈d.support,v i^d i))/(k:ℂ):=by
      congr 1
      apply sum_congr rfl
      intro b _
      rw [MvPolynomial.eval_eq]
      apply sum_congr rfl
      intro d _
      rw [signed_winding_monomial_center_factor]
      ring
    _=(∑d∈P.support,(∑b:rootsOfUnity k ℂ,(b.val:ℂ)^signedWindingMonomialCharge d)*
         (P.coeff d*∏i∈d.support,v i^d i))/(k:ℂ):=by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro d _
      rw [sum_mul]
    _=_:=by
      rw [sum_div]
      apply sum_congr rfl
      intro d _
      rw [signed_center_character_sum hk]
      by_cases D:(k:ℤ)∣signedWindingMonomialCharge d
      · rw [if_pos D,if_pos D,mul_comm (k:ℂ),mul_div_cancel_right₀ _ (by exact_mod_cast hk.ne')]
        rfl
      · rw [if_neg D,if_neg D,zero_mul,zero_div]

#print axioms actual_projected_signed_trace_neutral
#print axioms actual_signed_trace_center_projection_eval
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
