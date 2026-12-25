import AdS4CFT3.TwistedABJMActualActiveRURCertificate

/-! # Exact integer-parameter linear separator of the true active spectrum

Encode each genuine saturated coefficient point by the
polynomial whose coefficients are its actual coordinates.
Different points give different polynomials. The union of
roots of all pairwise differences is finite. Among the
first bad.card+1 nonnegative integers at least one avoids
that union, and the corresponding power-weighted linear
coordinate functional separates *every* actual active
root. This is an existence and finite-search construction,
not an assumption of favorable angular sectors or of an
already computed enumeration.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualActiveCoordinatePolynomial(e:WeylBoundaryVariable N≃Fin (Fintype.card (WeylBoundaryVariable N)))
    (v:WeylBoundaryVariable N→ℂ):ℂ[X]:=
  ∑u:WeylBoundaryVariable N,C (v u)*X^(e u).val

theorem actual_active_coordinate_polynomial_coeff
    (e:WeylBoundaryVariable N≃Fin (Fintype.card (WeylBoundaryVariable N)))
    (v:WeylBoundaryVariable N→ℂ)(u:WeylBoundaryVariable N):
    (actualActiveCoordinatePolynomial e v).coeff (e u).val=v u:=by
  unfold actualActiveCoordinatePolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  have h(j:WeylBoundaryVariable N):(e u).val=(e j).val↔u=j:=
    ⟨fun E=>e.injective (Fin.ext E),fun E=>by rw [E]⟩
  simp [h]

theorem actual_active_coordinate_polynomial_injective
    (e:WeylBoundaryVariable N≃Fin (Fintype.card (WeylBoundaryVariable N))):
    Function.Injective (actualActiveCoordinatePolynomial e):=by
  intro v w E
  funext u
  have J:=congrArg (fun p:ℂ[X]=>p.coeff (e u).val) E
  rwa [actual_active_coordinate_polynomial_coeff,actual_active_coordinate_polynomial_coeff] at J

def actualActiveLinearSeparator(e:WeylBoundaryVariable N≃Fin (Fintype.card (WeylBoundaryVariable N)))
    (m:ℕ):WeylBoundaryPolynomial N:=
  ∑u:WeylBoundaryVariable N,MvPolynomial.C ((m:ℂ)^(e u).val)*MvPolynomial.X u

theorem actual_active_linear_separator_eval
    (e:WeylBoundaryVariable N≃Fin (Fintype.card (WeylBoundaryVariable N)))
    (m:ℕ)(v:WeylBoundaryVariable N→ℂ):
    MvPolynomial.eval v (actualActiveLinearSeparator e m)=(actualActiveCoordinatePolynomial e v).eval (m:ℂ):=by
  unfold actualActiveLinearSeparator actualActiveCoordinatePolynomial
  simp only [map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact sum_congr rfl (fun _ _=>mul_comm _ _)

theorem actual_finite_active_saturated_separator(ny:∀a,Y a≠0)(B:balanced Y)
    (e:WeylBoundaryVariable N≃Fin (Fintype.card (WeylBoundaryVariable N))):
    ∃m:ℕ,Function.Injective (fun v:ActualActiveSaturatedPoint N k τ Y=>
      MvPolynomial.eval v.val (actualActiveLinearSeparator e m)):=by
  let Z:=ActualActiveSaturatedPoint N k τ Y
  letI:Finite (ActiveQuotientPoint N k τ Y):=finite_active_quotient_spectrum N k τ Y
  letI:Finite Z:=Finite.of_injective (actualActiveSaturatedEquiv ny B).symm
    (actualActiveSaturatedEquiv ny B).symm.injective
  letI:Fintype Z:=Fintype.ofFinite Z
  let P(v:Z):ℂ[X]:=actualActiveCoordinatePolynomial e v.val
  have Pi:Function.Injective P:=fun v w H=>Subtype.ext (actual_active_coordinate_polynomial_injective e H)
  let pairs:Finset (Z×Z):=univ.filter (fun a=>a.1≠a.2)
  let bad:Finset ℂ:=pairs.biUnion (fun a=>(P a.1-P a.2).roots.toFinset)
  let cand:Finset ℂ:=(range (bad.card+1)).image (fun m:ℕ=>(m:ℂ))
  have ccard:cand.card=bad.card+1:=by
    unfold cand
    rw [card_image_of_injective _ (Nat.cast_injective : Function.Injective (fun m:ℕ=>(m:ℂ))),card_range]
  have notsub:¬cand⊆bad:=by
    intro H
    have E:=card_le_card H
    rw [ccard] at E
    omega
  obtain ⟨t,T,NT⟩:=Finset.not_subset.mp notsub
  obtain ⟨m,_,E⟩:=Finset.mem_image.mp T
  subst t
  refine ⟨m,?_⟩
  intro v w H
  change MvPolynomial.eval v.val (actualActiveLinearSeparator e m)=MvPolynomial.eval w.val (actualActiveLinearSeparator e m) at H
  by_contra ne
  have NZ:P v-P w≠0:=sub_ne_zero.mpr (fun E=>ne (Pi E))
  have V:(P v-P w).IsRoot (m:ℂ):=by
    change (P v-P w).eval (m:ℂ)=0
    rw [eval_sub,←actual_active_linear_separator_eval e m v.val,←actual_active_linear_separator_eval e m w.val,H,sub_self]
  apply NT
  apply Finset.mem_biUnion.mpr
  exact ⟨(v,w),by simp [pairs,ne],Multiset.mem_toFinset.mpr ((Polynomial.mem_roots NZ).mpr V)⟩

#print axioms actual_finite_active_saturated_separator
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
