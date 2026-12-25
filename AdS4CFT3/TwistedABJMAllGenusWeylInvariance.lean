import AdS4CFT3.TwistedABJMPrincipalAllGenusWeylLimit
import AdS4CFT3.TwistedABJMActiveQuotientOrbits
/-! # Physical all-genus integer-flux weight is a Weyl-orbit observable
The genuine quotient gauge determinant is invariant under
independent permutations of both physical gauge spectra:
characteristic coefficients are unchanged and Cartan plus
complete matter-denominator products relabel exactly. The
actual lifted Ramond products relabel as well. Any different
Cartan square-root choices on the permuted roots give the same
term by the already verified magnetic twist balance. Thus the
full signed all-genus weight descends to the actual active
Weyl quotient, retaining the physical chemical lift. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

theorem actual_cartan_independent_permutations(x y:Fin N→ℂ)(ex ey:Equiv.Perm (Fin N)):
    cartanWeight (x∘ex) (y∘ey)=cartanWeight x y:=by
  unfold cartanWeight
  simp only [Function.comp_apply,mul_pow,prod_mul_distrib]
  rw [Equiv.prod_comp ex (fun i=>x i^(Fintype.card (Fin N))),Equiv.prod_comp ey (fun i=>y i^(Fintype.card (Fin N)))]

theorem actual_denominator_complete_pairs(Y:Flavors)(z:CoeffPoint N):
    (∏u:CoeffIndex N,clearedDenominatorRows Y z u)=
      (∏i:Fin N,∏j:Fin N,edgeDen Y (lowerTuple z i) (upperTuple z j))^2:=by
  rw [Fintype.prod_sum_type,pow_two]
  change (∏i:Fin N,∏j:Fin N,edgeDen Y (lowerTuple z i) (upperTuple z j))*
    (∏j:Fin N,∏i:Fin N,edgeDen Y (lowerTuple z i) (upperTuple z j))=_
  rw [Finset.prod_comm (f:=fun j i=>edgeDen Y (lowerTuple z i) (upperTuple z j))]

theorem complete_pair_independent_permutations(f:ℂ→ℂ→ℂ)(x y:Fin N→ℂ)(ex ey:Equiv.Perm (Fin N)):
    (∏i:Fin N,∏j:Fin N,f ((x∘ex) i) ((y∘ey) j))=∏i:Fin N,∏j:Fin N,f (x i) (y j):=by
  simp only [Function.comp_apply]
  have E(i:Fin N):(∏j:Fin N,f (x (ex i)) (y (ey j)))=∏j:Fin N,f (x (ex i)) (y j):=
    Equiv.prod_comp ey (fun j=>f (x (ex i)) (y j))
  simp_rw [E]
  exact Equiv.prod_comp ex (fun i=>∏j:Fin N,f (x i) (y j))

theorem quotient_extendedGauge_Weyl_invariant(k:ℕ)(τ:ℂ)(Y:Flavors){z w:CoeffPoint N}
    (H:WeylEquivalent z w):
    extendedGaugeFactor k τ Y z=extendedGaugeFactor k τ Y w:=by
  have E:=coefficientMap_permutation_invariant H
  obtain ⟨ex,ey,X,Z⟩:=H
  unfold extendedGaugeFactor quotientDetFactor
  rw [E,actual_denominator_complete_pairs,actual_denominator_complete_pairs,X,Z,
    actual_cartan_independent_permutations,complete_pair_independent_permutations]

theorem originalGauge_Weyl_invariant {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    {z w:CoeffPoint N}(ZW:WeylEquivalent z w)
    (H:OriginalRegularVacuum k τ Y z)(G:OriginalRegularVacuum k τ Y w):
    physicalGaugeFactor k τ Y z=physicalGaugeFactor k τ Y w:=by
  obtain ⟨X,Z,R,S⟩:=H
  obtain ⟨X',Z',R',S'⟩:=G
  rw [original_gauge_factor_quotient ny B X Z R S,original_gauge_factor_quotient ny B X' Z' R' S',
    quotient_extendedGauge_Weyl_invariant k τ Y ZW]

theorem liftedMatterProducts_Weyl_invariant(H:Flavors)(p q:Fin N→ℂ)(ex ey:Equiv.Perm (Fin N))(a:Fin 4):
    liftedMatterProducts H (p∘ex) (q∘ey) a=liftedMatterProducts H p q a:=
  complete_pair_independent_permutations (fun x y=>liftedRamond H x y a) p q ex ey

theorem actual_all_genus_Weyl_invariance(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(Hf:Flavors)
    {z w:CoeffPoint N}(ZW:WeylEquivalent z w)
    (H:OriginalRegularVacuum k τ Y z)(G:OriginalRegularVacuum k τ Y w)
    (p q p' q':Fin N→ℂ)
    (P:∀i,p i^2=lowerTuple z i)(Q:∀j,q j^2=upperTuple z j)
    (P':∀i,p' i^2=lowerTuple w i)(Q':∀j,q' j^2=upperTuple w j):
    actualAllGenusLiftedTerm g n k τ Y Hf z p q=
      actualAllGenusLiftedTerm g n k τ Y Hf w p' q':=by
  have gauge:=originalGauge_Weyl_invariant ny B ZW H G
  obtain ⟨ex,ey,X,Z⟩:=ZW
  have pEq(i:Fin N):((p'∘ex) i)^2=p i^2:=by rw [P,Function.comp_apply,P',X];rfl
  have qEq(j:Fin N):((q'∘ey) j)^2=q j^2:=by rw [Q,Function.comp_apply,Q',Z];rfl
  have np(i:Fin N):p i≠0:=by intro E;exact H.2.2.1.1 i (by rw [←P i,E,zero_pow (by decide)])
  have nq(j:Fin N):q j≠0:=by intro E;exact H.2.2.1.2.1 j (by rw [←Q j,E,zero_pow (by decide)])
  rw [←actual_all_genus_independent_gauge_lifts g n Bn k τ Y Hf z p (p'∘ex) q (q'∘ey) pEq qEq np nq]
  unfold actualAllGenusLiftedTerm
  rw [gauge]
  simp_rw [liftedMatterProducts_Weyl_invariant Hf p' q' ex ey]

#print axioms actual_all_genus_Weyl_invariance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
