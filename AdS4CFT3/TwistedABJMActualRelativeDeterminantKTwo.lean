import AdS4CFT3.TwistedABJMActualRelativeDeterminantFixedParity
import AdS4CFT3.TwistedABJMActualRelativeDeterminantParseval
/-! # Level-two exact recovery of the signed determinant-sector budget

At k=2 there are two relative determinant labels ±1. If the
uninserted moment vanishes, Fourier projection gives
Z_ρ=ρ⁻¹ M₁/2 and hence |M₁|=Σ_ρ|Z_ρ| exactly.
In particular at every odd rank on the physical paired principal
flavor/paired flux, even-genus locus, the actual single determinant
Wilson insertion recovers the whole surviving signed sector budget
while the ordinary index is identically zero. This is distinct from
removing cancellations inside those sectors. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}{τ a:ℂ}{Y H:Flavors}

theorem actual_k_two_determinant_sector_from_moment(A:a^2=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (E:actualDeterminantMoment (N:=N) (k:=2) (τ:=τ) g n Bn ny B H a 0=0)
    {ρ:ℂ}(R:ρ^2=1):
    actualDeterminantSectorIndex (N:=N) (k:=2) (τ:=τ) g n Bn ny B H a ρ=
      ρ⁻¹*actualDeterminantMoment (N:=N) (k:=2) (τ:=τ) g n Bn ny B H a 1/2:=by
  rw [actual_determinant_sector_fourier (by decide:0<2) A R ny B g n Bn]
  rw [sum_range_succ,sum_range_succ,sum_range_zero,E]
  norm_num

theorem actual_k_two_determinant_recovers_sector_budget(A:a^2=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (E:actualDeterminantMoment (N:=N) (k:=2) (τ:=τ) g n Bn ny B H a 0=0):
    actualDeterminantSignedSectorBudget (N:=N) (k:=2) (τ:=τ) (by decide) g n Bn ny B H a=
      ‖actualDeterminantMoment (N:=N) (k:=2) (τ:=τ) g n Bn ny B H a 1‖:=by
  letI:NeZero (2:ℕ):=⟨by decide⟩
  letI:Fintype (rootsOfUnity 2 ℂ):=Fintype.ofFinite _
  unfold actualDeterminantSignedSectorBudget
  let M:=actualDeterminantMoment (N:=N) (k:=2) (τ:=τ) g n Bn ny B H a
  have Q(ρ:rootsOfUnity 2 ℂ):‖actualDeterminantSectorIndex (N:=N) (k:=2) (τ:=τ) g n Bn ny B H a ρ.val‖=‖M 1‖/2:=by
    rw [actual_k_two_determinant_sector_from_moment A ny B g n Bn E (actual_center_root_phase ρ),
      norm_div,norm_mul,norm_inv,actual_determinant_label_norm (by decide) ρ,inv_one,one_mul,norm_ofNat]
  change (∑ρ:rootsOfUnity 2 ℂ,‖actualDeterminantSectorIndex g n Bn ny B H a ρ.val‖)=‖M 1‖
  simp_rw [Q]
  rw [sum_const,card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity,nsmul_eq_mul]
  ring

theorem actual_paired_principal_k_two_odd_rank_det_recovers_budget
    {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    (nt:τ≠0)(R:a^2=τ)(ON:Odd N)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    actualDeterminantSignedSectorBudget (N:=N) (k:=2) (τ:=τ) (by decide)
      g n Bn (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ) a=
    ‖actualDeterminantMoment (N:=N) (k:=2) (τ:=τ) g n Bn (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ) a 1‖:=by
  dsimp only
  let θ:=halfTurnPrincipalAngles α β
  let P:=half_turn_principal_angles A A' B B'
  have E:=actual_paired_principal_even_det_moment_zero A A' B B' nt
    (by decide:0<2) (by decide:Even 2) ON g Eg n Bn E2 E3 a (by decide:Even 0)
  exact actual_k_two_determinant_recovers_sector_budget R (phaseFugacity_nonzero θ)
    (phaseFugacity_balanced P) g n Bn E

#print axioms actual_k_two_determinant_recovers_sector_budget
#print axioms actual_paired_principal_k_two_odd_rank_det_recovers_budget
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
