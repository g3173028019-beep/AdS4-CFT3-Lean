import AdS4CFT3.TwistedABJMActualRelativeDeterminantCoherenceBudget
/-! # Physical cross-sector cancellation is exactly the minority sign budget

Every actual relative determinant-sector sum is real at unit
physical parameters. With P the sum of positive parts and Q the
sum of negative parts of these sector sums, both nonnegative,
the actual sector-signed budget B=P+Q and complete Z=P−Q.
Hence the true inter-sector cancellation loss B−|Z| is exactly
2 min(P,Q). Intra-sector loss remains the separate A−B term.
This makes a precise phase diagnostic without asserting that
either sign budget is asymptotically suppressed. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

def actualDeterminantSectorSignBudget(hk:0<k)(positive:Bool)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a:ℂ):ℝ:=
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  ∑ρ:rootsOfUnity k ℂ,max
    (if positive then (actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val).re
     else -(actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val).re) 0

theorem actual_determinant_sector_sign_budget_nonnegative(hk:0<k)(positive:Bool)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ):
    0≤actualDeterminantSectorSignBudget (N:=N) (k:=k) (τ:=τ) hk positive g n Bn ny B H a:=by
  unfold actualDeterminantSectorSignBudget
  exact sum_nonneg fun _ _=>le_max_right _ _

theorem actual_determinant_real_sector_sign_decomposition(hk:0<k)(A:a^k=τ)(T:‖τ‖=1)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let ny:=unit_chemical_ne_zero U
    let P:=actualDeterminantSectorSignBudget (N:=N) (k:=k) (τ:=τ) hk true g n Bn ny B H a
    let Q:=actualDeterminantSectorSignBudget (N:=N) (k:=k) (τ:=τ) hk false g n Bn ny B H a
    P+Q=actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a∧
    P-Q=(originalActiveAllGenusIndex g n Bn N k τ ny B H).re:=by
  dsimp only
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let ny:=unit_chemical_ne_zero U
  let Z:=fun ρ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val
  have reality(ρ:rootsOfUnity k ℂ):Z ρ=(((Z ρ).re:ℝ):ℂ):=by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact actual_determinant_sector_real hk T U B HL g n Bn a ρ.val
  unfold actualDeterminantSectorSignBudget actualDeterminantSignedSectorBudget
  change ((∑ρ:rootsOfUnity k ℂ,max (Z ρ).re 0)+(∑ρ:rootsOfUnity k ℂ,max (- (Z ρ).re) 0)=
      ∑ρ:rootsOfUnity k ℂ,‖Z ρ‖)∧
    ((∑ρ:rootsOfUnity k ℂ,max (Z ρ).re 0)-(∑ρ:rootsOfUnity k ℂ,max (-(Z ρ).re) 0)=
      (originalActiveAllGenusIndex g n Bn N k τ ny B H).re)
  constructor
  · rw [←sum_add_distrib]
    apply sum_congr rfl
    intro ρ _
    have E:‖Z ρ‖=|(Z ρ).re|:=by nth_rw 1 [reality ρ];rw [Complex.norm_real,Real.norm_eq_abs]
    rw [E]
    by_cases h:0≤(Z ρ).re
    · rw [max_eq_left h,max_eq_right (by linarith),abs_of_nonneg h,add_zero]
    · have h':(Z ρ).re≤0:=le_of_not_ge h
      rw [max_eq_right h',max_eq_left (by linarith),abs_of_nonpos h',zero_add]
  · rw [actual_determinant_sectors_full_sum hk A ny B g n Bn,Complex.re_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro ρ _
    by_cases h:0≤(Z ρ).re
    · rw [max_eq_left h,max_eq_right (by linarith),sub_zero]
    · have h':(Z ρ).re≤0:=le_of_not_ge h
      rw [max_eq_right h',max_eq_left (by linarith),zero_sub,neg_neg]

theorem actual_determinant_cross_loss_minority(hk:0<k)(A:a^k=τ)(T:‖τ‖=1)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let ny:=unit_chemical_ne_zero U
    let P:=actualDeterminantSectorSignBudget (N:=N) (k:=k) (τ:=τ) hk true g n Bn ny B H a
    let Q:=actualDeterminantSectorSignBudget (N:=N) (k:=k) (τ:=τ) hk false g n Bn ny B H a
    actualDeterminantCrossSectorLoss (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a=2*min P Q:=by
  dsimp only
  let ny:=unit_chemical_ne_zero U
  let P:=actualDeterminantSectorSignBudget (N:=N) (k:=k) (τ:=τ) hk true g n Bn ny B H a
  let Q:=actualDeterminantSectorSignBudget (N:=N) (k:=k) (τ:=τ) hk false g n Bn ny B H a
  have E:=actual_determinant_real_sector_sign_decomposition (N:=N) hk A T U B HL g n Bn
  let Z:=originalActiveAllGenusIndex g n Bn N k τ ny B H
  have Zreal:Z=(Z.re:ℂ):=by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact complete_original_all_genus_index_real hk T U B HL g n Bn
  have Zn:‖Z‖=|Z.re|:=by nth_rw 1 [Zreal];rw [Complex.norm_real,Real.norm_eq_abs]
  change actualDeterminantSignedSectorBudget hk g n Bn ny B H a-‖Z‖=2*min P Q
  change P+Q=actualDeterminantSignedSectorBudget hk g n Bn ny B H a∧P-Q=Z.re at E
  rw [←E.1,Zn,←E.2]
  rcases le_total P Q with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (by linarith)]
    ring

#print axioms actual_determinant_real_sector_sign_decomposition
#print axioms actual_determinant_cross_loss_minority
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
