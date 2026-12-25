import AdS4CFT3.TwistedABJMActualRelativeDeterminantCoherenceBudget
import AdS4CFT3.TwistedABJMActualRelativeDeterminantPressure
/-! # Two genuinely distinct phase-loss scales in the physical full sum

At positive normalization budgets, define inner coherence B/A
and cross-sector coherence |Z|/B. Their product is the original
actual coherence ratio |Z|/A (on the physical unit source
convention). If Z is also nonzero, log|Z| is exactly log A plus
the two log coherence losses. Every determinant moment has
modulus ≤B, and B≤k times the maximal determinant moment; this
permits the entire determinant Fourier family to measure the
inner coherence scale to O(log k) in log pressure. It does not
remove inner-sector losses, and the uninserted moment can suffer
the additional cross-sector loss. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

def actualDeterminantInnerCoherence(hk:0<k)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a:ℂ):ℝ:=
  actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a/
    actualAllGenusAbsoluteSum g n Bn N k τ ny B H

def actualDeterminantCrossCoherence(hk:0<k)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a:ℂ):ℝ:=
  ‖originalActiveAllGenusIndex g n Bn N k τ ny B H‖/
    actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a

theorem actual_determinant_two_coherence_bounds(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (P:0<actualAllGenusAbsoluteSum g n Bn N k τ ny B H)
    (Q:0<actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a):
    let I:=actualDeterminantInnerCoherence (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a
    let C:=actualDeterminantCrossCoherence (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a
    0<I∧I≤1∧0≤C∧C≤1:=by
  dsimp only [actualDeterminantInnerCoherence,actualDeterminantCrossCoherence]
  have E:=actual_determinant_signed_budget_bounds (N:=N) (H:=H) hk A ny B g n Bn
  exact ⟨div_pos Q P,(div_le_one P).mpr E.2,div_nonneg (norm_nonneg _) Q.le,(div_le_one Q).mpr E.1⟩

theorem actual_determinant_coherence_factorization(hk:0<k)(T:‖τ‖=1)(U:∀b,‖Y b‖=1)(B:balanced Y)
    (HL:PhysicalHalfLift Y H)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ)
    (P:0<actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H)
    (Q:0<actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn (unit_chemical_ne_zero U) B H a):
    actualDeterminantInnerCoherence (N:=N) (k:=k) (τ:=τ) hk g n Bn (unit_chemical_ne_zero U) B H a*
      actualDeterminantCrossCoherence (N:=N) (k:=k) (τ:=τ) hk g n Bn (unit_chemical_ne_zero U) B H a=
      actualAllGenusCoherenceRatio g n Bn N k τ (unit_chemical_ne_zero U) B H:=by
  unfold actualDeterminantInnerCoherence actualDeterminantCrossCoherence
  rw [actual_signed_norm_is_absolute_times_coherence hk T U B HL g n Bn P]
  field_simp [P.ne',Q.ne']

theorem actual_determinant_two_layer_log_pressure(hk:0<k)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ)
    (P:0<actualAllGenusAbsoluteSum g n Bn N k τ ny B H)
    (Q:0<actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a)
    (R:0<‖originalActiveAllGenusIndex g n Bn N k τ ny B H‖):
    Real.log ‖originalActiveAllGenusIndex g n Bn N k τ ny B H‖=
      Real.log (actualAllGenusAbsoluteSum g n Bn N k τ ny B H)+
      Real.log (actualDeterminantInnerCoherence (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a)+
      Real.log (actualDeterminantCrossCoherence (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a):=by
  unfold actualDeterminantInnerCoherence actualDeterminantCrossCoherence
  rw [Real.log_div Q.ne' P.ne',Real.log_div R.ne' Q.ne']
  ring

theorem actual_determinant_moment_le_signed_sector_budget(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(m:ℕ):
    ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m‖≤
      actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  unfold actualDeterminantSignedSectorBudget
  rw [actual_determinant_moment_sector_decomposition hk A ny B g n Bn m]
  calc
    _≤∑ρ:rootsOfUnity k ℂ,‖(ρ.val:ℂ)^m*actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val‖:=
      norm_sum_le _ _
    _=_:=by
      apply sum_congr rfl
      intro ρ _
      rw [norm_mul,norm_pow,actual_determinant_label_norm hk ρ,one_pow,one_mul]

theorem actual_determinant_signed_sector_budget_le_k_max_moment(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(m:ℕ)
    (SM:∀j<k,‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a j‖≤
      ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m‖):
    actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a≤
      (k:ℝ)*‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m‖:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  obtain ⟨ρ,j,hj,SZ,_,E,_⟩:=actual_determinant_maximum_pair_exists (N:=N) (H:=H) hk A ny B g n Bn
  let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
  let Z:=fun σ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a σ.val
  unfold actualDeterminantSignedSectorBudget
  change (∑σ:rootsOfUnity k ℂ,‖Z σ‖)≤(k:ℝ)*‖M m‖
  calc
    _≤∑_σ:rootsOfUnity k ℂ,‖M m‖:=sum_le_sum (fun σ _=>(SZ σ).trans (E.trans (SM j hj)))
    _=_:=by rw [sum_const,card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity,nsmul_eq_mul]

theorem actual_determinant_max_moment_inner_log_loss(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(m:ℕ)
    (SM:∀j<k,‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a j‖≤
      ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m‖)
    (P:0<actualAllGenusAbsoluteSum g n Bn N k τ ny B H)
    (Q:0<actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a):
    let M:=‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m‖
    let X:=actualAllGenusAbsoluteSum g n Bn N k τ ny B H
    let I:=actualDeterminantInnerCoherence (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a
    (-Real.log k≤Real.log M-Real.log X-Real.log I∧
      Real.log M-Real.log X-Real.log I≤0):=by
  dsimp only [actualDeterminantInnerCoherence]
  let M:=‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m‖
  let X:=actualAllGenusAbsoluteSum g n Bn N k τ ny B H
  let S:=actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a
  have L:M≤S:=actual_determinant_moment_le_signed_sector_budget hk A ny B g n Bn m
  have U:S≤(k:ℝ)*M:=actual_determinant_signed_sector_budget_le_k_max_moment hk A ny B g n Bn m SM
  have K:0<(k:ℝ):=by exact_mod_cast hk
  change 0<S at Q
  have R:0<M:=by
    by_contra h
    have E:=mul_nonpos_of_nonneg_of_nonpos K.le (le_of_not_gt h)
    linarith
  have J:=Real.log_le_log R L
  have E:=Real.log_le_log Q U
  rw [Real.log_mul K.ne' R.ne'] at E
  rw [Real.log_div Q.ne' P.ne']
  change -Real.log k≤Real.log M-Real.log X-(Real.log S-Real.log X)∧
    Real.log M-Real.log X-(Real.log S-Real.log X)≤0
  exact ⟨by linarith,by linarith⟩

#print axioms actual_determinant_coherence_factorization
#print axioms actual_determinant_two_layer_log_pressure
#print axioms actual_determinant_max_moment_inner_log_loss
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
