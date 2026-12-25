import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorDecomposition
/-! # Bilinear determinant observable pairing of the true twisted index

The algebra of functions of the relative determinant label is smaller
than the full algebra of regular Bethe vacua. Restricting the physical
sum to it produces a bilinear pairing diagonal in the charge projectors.
Its radical is exactly the zero-weight charge sectors. In particular
an occupied charge sector may contribute a genuine nonzero operator but
lie in the radical because the original orbital weights cancel inside it.
No positivity or nondegenerate physical Frobenius pairing is presumed. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a ρ:ℂ}{Y H:Flavors}

def actualDeterminantLabelIndex(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(f:rootsOfUnity k ℂ→ℂ):ℂ:=
  actualAllGenusInsertedIndex g n Bn ny B H
    (fun o:Quotient (activeWeylSetoid N k τ Y)=>f (actualNormalizedRelativeLabel hk A o))

theorem actual_determinant_label_index_diagonal(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(f:rootsOfUnity k ℂ→ℂ):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    actualDeterminantLabelIndex (N:=N) hk A g n Bn ny B H f=
      ∑ρ:rootsOfUnity k ℂ,f ρ*actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let D:X → rootsOfUnity k ℂ:=actualNormalizedRelativeLabel hk A
  unfold actualDeterminantLabelIndex actualAllGenusInsertedIndex actualDeterminantSectorIndex
  change (∑o:X,f (D o)*w o)=
    ∑ρ:rootsOfUnity k ℂ,f ρ*(∑o:X,(if actualNormalizedRelativeDet a o=(ρ.val:ℂ) then 1 else 0)*w o)
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  symm
  calc
    _=f (D o)*((if actualNormalizedRelativeDet a o=((D o).val:ℂ) then 1 else 0)*w o):=by
      apply sum_eq_single (D o)
      · intro ρ _ ne
        have E:actualNormalizedRelativeDet a o≠(ρ.val:ℂ):=
          fun F=>ne ((actual_normalized_relative_label_eq_iff hk A o ρ).mp F).symm
        rw [if_neg E,zero_mul,mul_zero]
      · intro F
        exact False.elim (F (mem_univ _))
    _=f (D o)*w o:=by simp [D]

def actualDeterminantLabelPairing(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(f h:rootsOfUnity k ℂ→ℂ):ℂ:=
  actualDeterminantLabelIndex (N:=N) hk A g n Bn ny B H (fun ρ=>f ρ*h ρ)

theorem actual_determinant_label_pairing_diagonal(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(f h:rootsOfUnity k ℂ→ℂ):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    actualDeterminantLabelPairing (N:=N) hk A g n Bn ny B H f h=
      ∑ρ:rootsOfUnity k ℂ,(f ρ*h ρ)*
        actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val:=
  actual_determinant_label_index_diagonal hk A g n Bn ny B H _

theorem actual_determinant_label_pairing_test(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(f:rootsOfUnity k ℂ→ℂ)(ρ:rootsOfUnity k ℂ):
    actualDeterminantLabelPairing (N:=N) hk A g n Bn ny B H f (fun σ=>if σ=ρ then 1 else 0)=
      f ρ*actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  rw [actual_determinant_label_pairing_diagonal]
  calc
    _=(f ρ*(if ρ=ρ then 1 else 0))*
      actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val:=by
      apply sum_eq_single ρ
      · intro σ _ ne
        simp [ne]
      · intro E
        exact False.elim (E (mem_univ _))
    _=_:=by simp

theorem actual_determinant_label_pairing_radical(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(f:rootsOfUnity k ℂ→ℂ):
    (∀h:rootsOfUnity k ℂ→ℂ,actualDeterminantLabelPairing (N:=N) hk A g n Bn ny B H f h=0)↔
    ∀ρ:rootsOfUnity k ℂ,f ρ*
      actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val=0:=by
  constructor
  · intro E ρ
    rw [←actual_determinant_label_pairing_test hk A g n Bn ny B H f ρ]
    exact E _
  · intro E h
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    rw [actual_determinant_label_pairing_diagonal]
    apply sum_eq_zero
    intro ρ _
    rw [mul_comm (f ρ),mul_assoc,E ρ,mul_zero]

theorem actual_determinant_pairing_radical_iff_physical_zero(hk:0<k)(A:a^k=τ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors):
    (∀ρ:rootsOfUnity k ℂ,(∃o:Quotient (activeWeylSetoid N k τ Y),
       actualNormalizedRelativeLabel hk A o=ρ)→
       actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val≠0)↔
    (∀f:rootsOfUnity k ℂ→ℂ,
      (∀h:rootsOfUnity k ℂ→ℂ,actualDeterminantLabelPairing (N:=N) hk A g n Bn ny B H f h=0)→
      ∀o:Quotient (activeWeylSetoid N k τ Y),f (actualNormalizedRelativeLabel hk A o)=0):=by
  constructor
  · intro E f F o
    have G:=(actual_determinant_label_pairing_radical hk A g n Bn ny B H f).mp F
    exact (mul_eq_zero.mp (G _)).resolve_right (E _ ⟨o,rfl⟩)
  · intro E ρ O
    obtain ⟨o,Lo⟩:=O
    intro Z
    let f:rootsOfUnity k ℂ→ℂ:=fun σ=>if σ=ρ then 1 else 0
    have G:∀h:rootsOfUnity k ℂ→ℂ,actualDeterminantLabelPairing (N:=N) hk A g n Bn ny B H f h=0:=by
      apply (actual_determinant_label_pairing_radical hk A g n Bn ny B H f).mpr
      intro σ
      by_cases S:σ=ρ
      · subst σ
        rw [Z,mul_zero]
      · simp [f,S]
    have F:=E f G o
    rw [Lo] at F
    exact (one_ne_zero : (1:ℂ)≠0) (by simpa [f] using F)

#print axioms actual_determinant_label_index_diagonal
#print axioms actual_determinant_label_pairing_radical
#print axioms actual_determinant_pairing_radical_iff_physical_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
