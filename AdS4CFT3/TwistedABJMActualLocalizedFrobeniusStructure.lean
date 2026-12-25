import AdS4CFT3.TwistedABJMActualAllGenusSewing
/-! # The genuine all-genus localized Frobenius algebra

Take the finite actual active quotient spectrum at fixed
rank, level, chemical and topological fugacities. The
commutative algebra of functions on this spectrum carries
the sphere trace (sum of each actual K^{-1} times the
observable). Its diagonal pairing is nondegenerate because
each actual K is nonzero; the total sphere index itself
need not be nonzero. The diagonal coproduct is the
inverse-metric sewing operation, with coefficient K.

The actual complete original signed index at every genus
and balanced integral twist is exactly the sphere trace
of K^g times the three primitive magnetic characters.
These are genuine microscopic weights rather than a
separately chosen Frobenius normalization. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}
abbrev ActualBetheObservable(N k:ℕ)(τ:ℂ)(Y:Flavors):=ActiveQuotientPoint N k τ Y→ℂ

def actualSphereTrace(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(f:ActualBetheObservable N k τ Y):ℂ:=
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  ∑c:ActiveQuotientPoint N k τ Y,(quotientReferenceHandle ny B H c)⁻¹*f c

def actualFrobeniusPairing(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (f g:ActualBetheObservable N k τ Y):ℂ:=actualSphereTrace ny B H (f*g)

def actualBethePrimitive(c:ActiveQuotientPoint N k τ Y):ActualBetheObservable N k τ Y:=Pi.single c 1

theorem actual_bethe_primitive_idempotent(c:ActiveQuotientPoint N k τ Y):
    actualBethePrimitive c*actualBethePrimitive c=actualBethePrimitive c:=by
  funext d
  by_cases E:d=c
  · subst d;simp [actualBethePrimitive]
  · simp [actualBethePrimitive,Pi.single_eq_of_ne E]

theorem actual_bethe_primitive_orthogonal(c d:ActiveQuotientPoint N k τ Y)(ne:c≠d):
    actualBethePrimitive c*actualBethePrimitive d=0:=by
  funext e
  by_cases E:e=c
  · subst e;simp [actualBethePrimitive,Pi.single_eq_of_ne ne]
  · simp [actualBethePrimitive,Pi.single_eq_of_ne E]

theorem actual_frobenius_pairing_primitive(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (f:ActualBetheObservable N k τ Y)(c:ActiveQuotientPoint N k τ Y):
    actualFrobeniusPairing ny B H f (actualBethePrimitive c)=(quotientReferenceHandle ny B H c)⁻¹*f c:=by
  unfold actualFrobeniusPairing actualSphereTrace
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [sum_eq_single c]
  · simp [actualBethePrimitive]
  · intro d _ ne
    simp [actualBethePrimitive,Pi.single_eq_of_ne ne]
  · simp

theorem actual_frobenius_pairing_nondegenerate(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (f:ActualBetheObservable N k τ Y)(V:∀g:ActualBetheObservable N k τ Y,actualFrobeniusPairing ny B H f g=0):
    f=0:=by
  funext c
  have E:=V (actualBethePrimitive c)
  rw [actual_frobenius_pairing_primitive] at E
  exact (mul_eq_zero.mp E).resolve_left (inv_ne_zero (quotient_reference_handle_nonzero ny B L c))

def actualFrobeniusCoproduct(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (f:ActualBetheObservable N k τ Y)(c d:ActiveQuotientPoint N k τ Y):ℂ:=
  if c=d then quotientReferenceHandle ny B H c*f c else 0

theorem actual_frobenius_coproduct_counit_right(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (f:ActualBetheObservable N k τ Y)(c:ActiveQuotientPoint N k τ Y):
    actualSphereTrace ny B H (actualFrobeniusCoproduct ny B H f c)=f c:=by
  unfold actualSphereTrace
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [sum_eq_single c]
  · simp [actualFrobeniusCoproduct,←mul_assoc,inv_mul_cancel₀ (quotient_reference_handle_nonzero ny B L c)]
  · intro d _ ne
    simp [actualFrobeniusCoproduct,Ne.symm ne]
  · simp

theorem actual_frobenius_coproduct_counit_left(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (f:ActualBetheObservable N k τ Y)(d:ActiveQuotientPoint N k τ Y):
    actualSphereTrace ny B H (fun c=>actualFrobeniusCoproduct ny B H f c d)=f d:=by
  unfold actualSphereTrace
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [sum_eq_single d]
  · simp [actualFrobeniusCoproduct,←mul_assoc,inv_mul_cancel₀ (quotient_reference_handle_nonzero ny B L d)]
  · intro c _ ne
    simp [actualFrobeniusCoproduct,ne]
  · simp

theorem actual_frobenius_module_property(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (f g:ActualBetheObservable N k τ Y)(c d:ActiveQuotientPoint N k τ Y):
    actualFrobeniusCoproduct ny B H (f*g) c d=f c*actualFrobeniusCoproduct ny B H g c d∧
    actualFrobeniusCoproduct ny B H (f*g) c d=actualFrobeniusCoproduct ny B H f c d*g d:=by
  by_cases E:c=d
  · subst d
    simp [actualFrobeniusCoproduct,Pi.mul_apply]
    constructor <;> ring
  · simp [actualFrobeniusCoproduct,E]

theorem actual_frobenius_coproduct_coassociative(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (f:ActualBetheObservable N k τ Y)(a b c:ActiveQuotientPoint N k τ Y):
    actualFrobeniusCoproduct ny B H (fun x=>actualFrobeniusCoproduct ny B H f x c) a b=
      actualFrobeniusCoproduct ny B H (fun x=>actualFrobeniusCoproduct ny B H f a x) b c:=by
  by_cases A:a=b
  · subst b
    simp [actualFrobeniusCoproduct]
  · by_cases E:b=c
    · subst c;simp [actualFrobeniusCoproduct,A]
    · simp [actualFrobeniusCoproduct,A,E]

def actualHandleMagneticObservable(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(g:ℕ)(n:Fin 4→ℤ):
    ActualBetheObservable N k τ Y:=
  fun c=>(quotientReferenceHandle ny B H c)^g*
    (quotientMagneticCharacter ny B H 0 c)^(n 1)*
    (quotientMagneticCharacter ny B H 1 c)^(n 2)*
    (quotientMagneticCharacter ny B H 2 c)^(n 3)

theorem actual_complete_original_index_is_frobenius_trace(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      actualSphereTrace ny B H (actualHandleMagneticObservable (N:=N) (k:=k) (τ:=τ) ny B H g n):=by
  rw [original_active_all_genus_sum_is_quotient]
  unfold quotientActiveAllGenusIndex actualSphereTrace
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  apply sum_congr rfl
  intro c _
  rw [actual_quotient_flux_genus_factorization ny B L g n Bn]
  unfold actualHandleMagneticObservable
  simp only [←mul_assoc]
  have E:(quotientReferenceHandle ny B H c)^((g:ℤ)-1)=
      (quotientReferenceHandle ny B H c)⁻¹*(quotientReferenceHandle ny B H c)^g:=by
    rw [show (g:ℤ)-1=(-1)+(g:ℤ) by omega,zpow_add₀ (quotient_reference_handle_nonzero ny B L c),zpow_neg_one,zpow_natCast]
  rw [E]

#print axioms actual_frobenius_pairing_nondegenerate
#print axioms actual_frobenius_coproduct_coassociative
#print axioms actual_complete_original_index_is_frobenius_trace
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
