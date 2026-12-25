import AdS4CFT3.TwistedABJMActualDeterminantObservablePairing
/-! # Physical determinant-sector signed Hermitian form

At unit chemical/topological parameters the actual sector sums are
real. Inserting |f(D)|² therefore gives a real form with diagonal
entries precisely the sector indices; any negative sector is directly
visible by its true Wilson projector. Positivity of this genus/flux
dependent indexed form is *not* guaranteed by unitarity of the CFT.
The form need not be a Hilbert-space norm. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

def actualDeterminantLabelHermitian(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(f:rootsOfUnity k ℂ→ℂ):ℂ:=
  actualDeterminantLabelPairing (N:=N) hk A g n Bn ny B H (fun ρ=>conj (f ρ)) f

theorem actual_determinant_label_hermitian_re(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(f:rootsOfUnity k ℂ→ℂ):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    (actualDeterminantLabelHermitian (N:=N) hk A g n Bn ny B H f).re=
      ∑ρ:rootsOfUnity k ℂ,‖f ρ‖^2*
        (actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val).re:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  unfold actualDeterminantLabelHermitian
  rw [actual_determinant_label_pairing_diagonal,Complex.re_sum]
  apply sum_congr rfl
  intro ρ _
  rw [mul_comm (conj (f ρ)) (f ρ),Complex.mul_conj',←Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem actual_determinant_label_hermitian_real(hk:0<k)(A:a^k=τ)(T:‖τ‖=1)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(f:rootsOfUnity k ℂ→ℂ):
    (actualDeterminantLabelHermitian (N:=N) hk A g n Bn (unit_chemical_ne_zero U) B H f).im=0:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  unfold actualDeterminantLabelHermitian
  rw [actual_determinant_label_pairing_diagonal,Complex.im_sum]
  apply sum_eq_zero
  intro ρ _
  rw [mul_comm (conj (f ρ)) (f ρ),Complex.mul_conj',←Complex.ofReal_pow,Complex.mul_im,
    actual_determinant_sector_real hk T U B HL,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,add_zero]

theorem actual_determinant_label_hermitian_projector(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(ρ:rootsOfUnity k ℂ):
    actualDeterminantLabelHermitian (N:=N) hk A g n Bn ny B H (fun σ=>if σ=ρ then 1 else 0)=
      actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val:=by
  unfold actualDeterminantLabelHermitian
  rw [actual_determinant_label_pairing_test]
  simp

theorem actual_determinant_label_hermitian_nonnegative_iff(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors):
    (∀f:rootsOfUnity k ℂ→ℂ,0≤(actualDeterminantLabelHermitian (N:=N) hk A g n Bn ny B H f).re)↔
    (∀ρ:rootsOfUnity k ℂ,0≤(actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val).re):=by
  constructor
  · intro P ρ
    rw [←actual_determinant_label_hermitian_projector hk A g n Bn ny B H ρ]
    exact P _
  · intro P f
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    rw [actual_determinant_label_hermitian_re]
    exact sum_nonneg fun ρ _=>mul_nonneg (sq_nonneg _) (P ρ)

#print axioms actual_determinant_label_hermitian_real
#print axioms actual_determinant_label_hermitian_nonnegative_iff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
