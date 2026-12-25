import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorIndex
/-! # Source covariance of each physical relative determinant sector

With the exact all-N relative rescaling y→cy, τ→τ/c^k,
combine the normalization choice a→a/c. The original full
physical weights and the normalized discrete determinant labels
are both individually unchanged. Consequently every true
sector signed sum and each actual determinant moment are
invariant. If instead the same normalization a is retained
under a relative periodic rotation c^k=1, the labels are
permuted by c^N, and determinant moments gain c^(Nm).
No averaging across distinct sectors or generic occupancy claim. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c:ℂ}{Y H:Flavors}

theorem normalized_relative_det_scale_choice {a:ℂ}(A:a^k=τ)(c:ℂ):
    (a/c)^k=relativeTopologicalHolonomy k c τ:=by
  rw [div_pow,A,relativeTopologicalHolonomy]

theorem actual_relative_det_inserted_transport(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ)(F:ℂ→ℂ):
    actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=relativeTopologicalHolonomy k c τ)
      g n Bn (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
      (relativeTopologicalFlavor t H) (fun o=>F (actualNormalizedRelativeDet (a/c) o))=
    actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H
      (fun o=>F (actualNormalizedRelativeDet a o)):=by
  let Y':=relativeTopologicalFlavor c Y
  let τ':=relativeTopologicalHolonomy k c τ
  let ny':=relative_topological_flavor_nonzero nc ny
  let B':=relative_topological_flavor_balanced nc B
  let H':=relativeTopologicalFlavor t H
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let X':=Quotient (activeWeylSetoid N k τ' Y')
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ' ny' B')
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let w':X'→ℂ:=physicalWeylOrbitalWeight g n Bn ny' B' H'
  let e:X≃X':=relativeTopologicalOrbitEquiv nc ny
  unfold actualAllGenusInsertedIndex
  change (∑o:X',F (actualNormalizedRelativeDet (a/c) o)*w' o)=∑o:X,F (actualNormalizedRelativeDet a o)*w o
  calc
    _=∑o:X,F (actualNormalizedRelativeDet (a/c) (e o))*w' (e o):=
      (Equiv.sum_comp e (fun q=>F (actualNormalizedRelativeDet (a/c) q)*w' q)).symm
    _=_:=by
      apply sum_congr rfl
      intro o _
      rw [show w' (e o)=w o from relative_topological_orbit_weight nc ny B nt T g n Bn o,
        show actualNormalizedRelativeDet (a/c) (e o)=actualNormalizedRelativeDet a o from
          actual_normalized_relative_det_rescaling nc ny a o]

theorem actual_relative_det_sector_transport(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a ρ:ℂ):
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=relativeTopologicalHolonomy k c τ)
      g n Bn (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
      (relativeTopologicalFlavor t H) (a/c) ρ=
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ:=
  actual_relative_det_inserted_transport nc ny B nt T g n Bn a (fun D=>if D=ρ then 1 else 0)

theorem actual_relative_det_moment_transport(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ)(m:ℕ):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=relativeTopologicalHolonomy k c τ)
      g n Bn (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
      (relativeTopologicalFlavor t H) (a/c) m=
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m:=
  actual_relative_det_inserted_transport nc ny B nt T g n Bn a (fun D=>D^m)

theorem actual_normalized_relative_det_choice_scale (c a:ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualNormalizedRelativeDet (c*a) o=c^N*actualNormalizedRelativeDet a o:=by
  unfold actualNormalizedRelativeDet
  rw [mul_pow,mul_assoc]

theorem actual_relative_det_sector_choice_scale(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a ρ:ℂ):
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H (c*a) (c^N*ρ)=
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ:=by
  unfold actualDeterminantSectorIndex actualAllGenusInsertedIndex
  apply sum_congr rfl
  intro o _
  have E:c^N*actualNormalizedRelativeDet a o=c^N*ρ↔actualNormalizedRelativeDet a o=ρ:=
    ⟨mul_left_cancel₀ (pow_ne_zero _ nc),congrArg (fun z:ℂ=>c^N*z)⟩
  simp only [actual_normalized_relative_det_choice_scale,E]

theorem actual_relative_det_moment_choice_scale(ny:∀a,Y a≠0)(B:balanced Y)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(c a:ℂ)(m:ℕ):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H (c*a) m=
    c^(N*m)*actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m:=by
  unfold actualDeterminantMoment actualAllGenusInsertedIndex
  rw [mul_sum]
  apply sum_congr rfl
  intro o _
  simp only [actual_normalized_relative_det_choice_scale,mul_pow,←pow_mul,mul_assoc]

theorem actual_relative_period_sector_permutation(nc:c≠0)(C:c^k=1)(ny:∀a,Y a≠0)(B:balanced Y)
    {t:ℂ}(nt:t≠0)(T:t^2=c)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a ρ:ℂ):
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ)
      g n Bn (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
      (relativeTopologicalFlavor t H) a (c^N*ρ)=
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ:=by
  have E:=actual_relative_det_sector_transport (N:=N) (k:=k) (τ:=τ) (H:=H) nc ny B nt T g n Bn a ρ
  have Q:relativeTopologicalHolonomy k c τ=τ:=by rw [relativeTopologicalHolonomy,C,div_one]
  rw [Q] at E
  have F:=actual_relative_det_sector_choice_scale (N:=N) (k:=k) (τ:=τ) (H:=relativeTopologicalFlavor t H)
    nc (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
    g n Bn (a/c) ρ
  rw [show c*(a/c)=a by field_simp [nc]] at F
  exact F.trans E

theorem actual_relative_period_moment_phase(nc:c≠0)(C:c^k=1)(ny:∀a,Y a≠0)(B:balanced Y)
    {t:ℂ}(nt:t≠0)(T:t^2=c)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ)(m:ℕ):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ)
      g n Bn (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
      (relativeTopologicalFlavor t H) a m=
      c^(N*m)*actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m:=by
  have E:=actual_relative_det_moment_transport (N:=N) (k:=k) (τ:=τ) (H:=H) nc ny B nt T g n Bn a m
  have Q:relativeTopologicalHolonomy k c τ=τ:=by rw [relativeTopologicalHolonomy,C,div_one]
  rw [Q] at E
  have F:=actual_relative_det_moment_choice_scale (N:=N) (k:=k) (τ:=τ) (H:=relativeTopologicalFlavor t H)
    (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
    g n Bn c (a/c) m
  rw [show c*(a/c)=a by field_simp [nc],E] at F
  exact F

#print axioms actual_relative_det_sector_transport
#print axioms actual_relative_period_sector_permutation
#print axioms actual_relative_period_moment_phase
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
