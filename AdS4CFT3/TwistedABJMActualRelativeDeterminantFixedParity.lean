import AdS4CFT3.TwistedABJMActualRelativeDeterminantReflection
import AdS4CFT3.TwistedABJMActualPrincipalFlavorReflection
import AdS4CFT3.TwistedABJMActualRelativeDeterminantCoherenceBudget
/-! # Where the genuine half-turn cancellation lives

On the old physical fixed paired-flavor/paired-flux locus at
even positive level, odd rank and even genus, the actual
uninserted index vanishes by the exact weight sign. The determinant
refinement reveals that this sign pairs *different* labels:
Z_{-ρ}=-Z_ρ. Hence the cancellation includes exact opposite
determinant sectors; the even determinant moments vanish, while
odd moments are not forced to vanish by this pairing.
At k=2, the only odd moment has modulus equal to the entire
sector-signed budget. Internal sector cancellations are still
possible, especially beyond rank one. No generic extrapolation.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_half_turn_fixed_paired_flux_phase(ON:Odd N){g:ℕ}(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    halfTurnGeneralFluxPhase N n= -1:=by
  have F:n 0+n 1=1-(g:ℤ):=by
    rw [Fin.sum_univ_four,E2,E3] at Bn
    omega
  unfold halfTurnGeneralFluxPhase
  rw [F]
  exact half_turn_paired_parity_odd_rank_even_genus ON Eg

theorem actual_half_turn_paired_flux_fixed(n:Fin 4→ℤ)(E2:n 2=n 0)(E3:n 3=n 1):
    halfTurnFluxReflection n=n:=by
  funext a
  fin_cases a
  · exact E2
  · exact E3
  · exact E2.symm
  · exact E3.symm

theorem actual_fixed_half_turn_det_sector_opposite(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (Yfix:halfTurnFlavorReflection Y=Y)(Hfix:halfTurnHalfLiftReflection H=H)
    (nt:τ≠0)(hk:0<k)(Ek:Even k)(ON:Odd N)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)(a ρ:ℂ):
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a (-ρ)=
      -actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ:=by
  obtain ⟨c,nc,C⟩:=half_turn_paired_compensation_exists hk nt
  have E:=actual_half_turn_det_sector_covariance (N:=N) ny B L nc nt C g n Bn a ρ
  have K:halfTurnHolonomy k τ=τ:=by unfold halfTurnHolonomy;rw [Ek.neg_pow,one_pow,one_mul]
  rw [K,Hfix,ON.neg_one_pow,neg_one_mul,actual_half_turn_fixed_paired_flux_phase ON Eg n Bn E2 E3,neg_one_mul] at E
  let F:{A:Flavors // (∀a,A a≠0)∧balanced A}→{m:Fin 4→ℤ // ∑a:Fin 4,m a=2*(1-(g:ℤ))}→ℂ:=
    fun A m=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g m.val m.property A.property.1 A.property.2 H a (-ρ)
  have DY:(⟨Y,ny,B⟩:{A:Flavors // (∀a,A a≠0)∧balanced A})=
    ⟨halfTurnFlavorReflection Y,half_turn_flavor_reflection_nonzero ny,half_turn_flavor_reflection_balanced B⟩:=
    Subtype.ext Yfix.symm
  have Dn:(⟨n,Bn⟩:{m:Fin 4→ℤ // ∑a:Fin 4,m a=2*(1-(g:ℤ))})=
    ⟨halfTurnFluxReflection n,half_turn_flux_reflection_balanced Bn⟩:=
    Subtype.ext (actual_half_turn_paired_flux_fixed n E2 E3).symm
  exact (congrArg₂ F DY Dn).trans E

theorem actual_fixed_half_turn_even_det_moment_zero(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (Yfix:halfTurnFlavorReflection Y=Y)(Hfix:halfTurnHalfLiftReflection H=H)
    (nt:τ≠0)(hk:0<k)(Ek:Even k)(ON:Odd N)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)(a:ℂ){m:ℕ}(Em:Even m):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m=0:=by
  obtain ⟨c,nc,C⟩:=half_turn_paired_compensation_exists hk nt
  have E:=actual_half_turn_det_moment_covariance (N:=N) ny B L nc nt C g n Bn a m
  have K:halfTurnHolonomy k τ=τ:=by unfold halfTurnHolonomy;rw [Ek.neg_pow,one_pow,one_mul]
  rw [K,Hfix,(Em.mul_left N).neg_pow,one_pow,one_mul,
    actual_half_turn_fixed_paired_flux_phase ON Eg n Bn E2 E3,neg_one_mul] at E
  let F:{A:Flavors // (∀a,A a≠0)∧balanced A}→{v:Fin 4→ℤ // ∑a:Fin 4,v a=2*(1-(g:ℤ))}→ℂ:=
    fun A v=>actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g v.val v.property A.property.1 A.property.2 H a m
  have DY:(⟨Y,ny,B⟩:{A:Flavors // (∀a,A a≠0)∧balanced A})=
    ⟨halfTurnFlavorReflection Y,half_turn_flavor_reflection_nonzero ny,half_turn_flavor_reflection_balanced B⟩:=
    Subtype.ext Yfix.symm
  have Dn:(⟨n,Bn⟩:{v:Fin 4→ℤ // ∑a:Fin 4,v a=2*(1-(g:ℤ))})=
    ⟨halfTurnFluxReflection n,half_turn_flux_reflection_balanced Bn⟩:=
    Subtype.ext (actual_half_turn_paired_flux_fixed n E2 E3).symm
  have Q:= (congrArg₂ F DY Dn).trans E
  change actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m=
    -actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m at Q
  linear_combination Q/2

theorem actual_half_turn_paired_principal_reflection_fixed(α β:ℝ):
    principalHalfTurnReflection (halfTurnPrincipalAngles α β)=halfTurnPrincipalAngles α β:=by
  funext a
  fin_cases a <;>simp [principalHalfTurnReflection,halfTurnPrincipalAngles] <;>ring

theorem actual_paired_principal_det_sector_opposite {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    (nt:τ≠0)(hk:0<k)(Ek:Even k)(ON:Odd N)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)(a ρ:ℂ):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ) a (-ρ)=
    -actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ) a ρ:=by
  dsimp only
  let θ:=halfTurnPrincipalAngles α β
  let P:=half_turn_principal_angles A A' B B'
  have F:principalHalfTurnReflection θ=θ:=actual_half_turn_paired_principal_reflection_fixed α β
  have Yfix:halfTurnFlavorReflection (phaseFugacity θ)=phaseFugacity θ:=by
    rw [←principal_half_turn_reflection_phase θ,F]
  have Hfix:halfTurnHalfLiftReflection (principalHalfFugacity θ)=principalHalfFugacity θ:=by
    rw [←principal_half_turn_reflection_half_lift θ,F]
  exact actual_fixed_half_turn_det_sector_opposite (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)
    (principal_half_fugacity_valid P) Yfix Hfix nt hk Ek ON g Eg n Bn E2 E3 a ρ

theorem actual_paired_principal_even_det_moment_zero {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    (nt:τ≠0)(hk:0<k)(Ek:Even k)(ON:Odd N)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)(a:ℂ){m:ℕ}(Em:Even m):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ) a m=0:=by
  dsimp only
  let θ:=halfTurnPrincipalAngles α β
  let P:=half_turn_principal_angles A A' B B'
  have F:principalHalfTurnReflection θ=θ:=actual_half_turn_paired_principal_reflection_fixed α β
  have Yfix:halfTurnFlavorReflection (phaseFugacity θ)=phaseFugacity θ:=by
    rw [←principal_half_turn_reflection_phase θ,F]
  have Hfix:halfTurnHalfLiftReflection (principalHalfFugacity θ)=principalHalfFugacity θ:=by
    rw [←principal_half_turn_reflection_half_lift θ,F]
  exact actual_fixed_half_turn_even_det_moment_zero (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)
    (principal_half_fugacity_valid P) Yfix Hfix nt hk Ek ON g Eg n Bn E2 E3 a Em

#print axioms actual_paired_principal_det_sector_opposite
#print axioms actual_paired_principal_even_det_moment_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
