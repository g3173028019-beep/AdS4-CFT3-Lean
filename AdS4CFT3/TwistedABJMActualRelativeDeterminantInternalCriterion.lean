import AdS4CFT3.TwistedABJMActualRelativeDeterminantCoherenceBudget
import AdS4CFT3.TwistedABJMActualRelativeDeterminantPressure
import AdS4CFT3.TwistedABJMActualCenterFixedPhaseBudget
/-! # One-sector physical internal coherence criterion

At positive unit physical sources and the even-exponent convention
(g−1 even and independent magnetic exponents even), each original
anti-center-fixed weight is strictly positive real. Restrict the
actual finite original sum to ONE determinant label. Let Aρ be its
absolute budget, Fρ the absolute budget of the genuinely nonfixed
orbits inside it. The exact sector real deficit is ≤2Fρ. If
Fρ≤η Aρ with η<1/2, that sector's actual signed weight is at least
(1−2η)Aρ in real part. If it contains a large genuine orbit, one
of the first k actual determinant moments is at least that orbit's
modulus times (1−2η), regardless of all other sectors' phases.
No assertion that the physical conditional nonfixed bound holds
automatically; it is weaker than controlling the entire spectrum.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a ell:ℂ}{Y H:Flavors}

def actualDeterminantSectorNonfixedBudget(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(H:Flavors)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a ρ:ℂ):ℝ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _
    (finite_original_active_Weyl_spectrum N k τ (unit_chemical_ne_zero U) B)
  ∑o:Quotient (activeWeylSetoid N k τ Y),
    if actualNormalizedRelativeDet a o=ρ then
      (if actualAntiCenterFixed T nell L U B o then 0 else ‖physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o‖)
    else 0

theorem actual_determinant_sector_deficit_le_twice_nonfixed(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3)(a ρ:ℂ):
    actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a ρ-
      (actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a ρ).re≤
      2*actualDeterminantSectorNonfixedBudget (N:=N) T nell L U B H g n Bn a ρ:=by
  let ny:=unit_chemical_ne_zero U
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let D:X→ℂ:=actualNormalizedRelativeDet a
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  unfold actualDeterminantSectorAbsoluteBudget actualDeterminantSectorIndex actualAllGenusInsertedIndex
    actualDeterminantSectorNonfixedBudget
  change ((∑o:X,if D o=ρ then ‖w o‖ else 0)-
    (∑o:X,(if D o=ρ then (1:ℂ) else 0)*w o).re)≤
      2*(∑o:X,if D o=ρ then (if actualAntiCenterFixed T nell L U B o then 0 else ‖w o‖) else 0)
  rw [Complex.re_sum,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro o _
  by_cases F:D o=ρ
  · rw [if_pos F,if_pos F,if_pos F,one_mul]
    by_cases Q:actualAntiCenterFixed T nell L U B o
    · rw [if_pos Q]
      obtain ⟨r,p,R⟩:=actual_anti_center_fixed_even_exponents_positive T nell L U B HL
        g n Bn t m1 m2 m3 G E1 E2 E3 o Q
      change w o=(r:ℂ) at R
      rw [R,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
      simp
    · rw [if_neg Q]
      have H:=Complex.abs_re_le_norm (w o)
      linarith [(abs_le.mp H).1]
  · simp [F]

theorem actual_determinant_sector_re_lower (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3)(a ρ:ℂ)
    (η:ℝ)(R:actualDeterminantSectorNonfixedBudget (N:=N) T nell L U B H g n Bn a ρ≤
      η*actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a ρ):
    (1-2*η)*actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a ρ≤
      (actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a ρ).re:=by
  have E:=actual_determinant_sector_deficit_le_twice_nonfixed (N:=N) T nell L U B HL g n Bn t m1 m2 m3 G E1 E2 E3 a ρ
  linarith

theorem actual_determinant_sector_absolute_contains_orbit(ny:∀b,Y b≠0)(B:balanced Y)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    ‖physicalWeylOrbitalWeight g n Bn ny B H o‖≤
      actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a (actualNormalizedRelativeDet a o):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let D:X→ℂ:=actualNormalizedRelativeDet a
  unfold actualDeterminantSectorAbsoluteBudget
  change ‖w o‖≤∑p:X,if D p=D o then ‖w p‖ else 0
  simpa using
    single_le_sum (f:=fun p:X=>if D p=D o then ‖w p‖ else 0) (fun p _=>by split_ifs <;>positivity) (mem_univ o)

theorem actual_determinant_moment_abs_le_all_absolute(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(j:ℕ):
    ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a j‖≤
      actualAllGenusAbsoluteSum g n Bn N k τ ny B H:=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let D:X→ℂ:=actualNormalizedRelativeDet a
  unfold actualDeterminantMoment actualAllGenusInsertedIndex actualAllGenusAbsoluteSum
  change ‖∑o:X,D o^j*w o‖≤∑o:X,‖w o‖
  calc
    _≤∑o:X,‖D o^j*w o‖:=norm_sum_le _ _
    _=_:=by
      apply sum_congr rfl
      intro o _
      rw [norm_mul,norm_pow,show ‖D o‖=1 from actual_normalized_relative_det_norm hk A o,one_pow,one_mul]

theorem actual_determinant_sector_le_max_moment(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ρ:rootsOfUnity k ℂ)(m:ℕ)
    (SM:∀j<k,‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a j‖≤
      ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m‖):
    ‖actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val‖≤
      ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m‖:=by
  obtain ⟨σ,j,hj,SZ,_,L,_⟩:=actual_determinant_maximum_pair_exists (N:=N) (H:=H) hk A ny B g n Bn
  exact (SZ ρ).trans (L.trans (SM j hj))

theorem actual_determinant_one_sector_moment_bounds(hk:0<k)(A:a^k=τ)
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀b,‖Y b‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3)
    (o:Quotient (activeWeylSetoid N k τ Y))(m:ℕ)
    (SM:∀j<k,‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a j‖≤
      ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a m‖)
    (η:ℝ)(et:η<1/2)
    (R:actualDeterminantSectorNonfixedBudget (N:=N) T nell L U B H g n Bn a (actualNormalizedRelativeDet a o)≤
      η*actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a (actualNormalizedRelativeDet a o)):
    (1-2*η)*‖physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o‖≤
      ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a m‖∧
    ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a m‖≤
      actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H:=by
  let ny:=unit_chemical_ne_zero U
  let ρ:=actualNormalizedRelativeLabel hk A o
  let D:=actualNormalizedRelativeDet a o
  have E:((ρ.val:ℂ))=D:=actual_normalized_relative_label_val hk A o
  refine ⟨?_,actual_determinant_moment_abs_le_all_absolute hk A ny B g n Bn m⟩
  calc
    _≤(1-2*η)*actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a D:=
      mul_le_mul_of_nonneg_left (actual_determinant_sector_absolute_contains_orbit ny B g n Bn a o) (by linarith)
    _≤(actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a D).re:=
      actual_determinant_sector_re_lower T nell L U B HL g n Bn t m1 m2 m3 G E1 E2 E3 a D η R
    _≤‖actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a D‖:=Complex.re_le_norm _
    _≤_:=by rw [←E];exact actual_determinant_sector_le_max_moment hk A ny B g n Bn ρ m SM

#print axioms actual_determinant_sector_deficit_le_twice_nonfixed
#print axioms actual_determinant_one_sector_moment_bounds
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
