import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorIndex
/-! # Complete physical decomposition into relative determinant sectors

There are exactly k possible charge labels at positive level,
not necessarily all occupied. Every active Weyl orbit belongs to
exactly one normalized label; the physical determinant Wilson
moments are the discrete Fourier transform of the true sector
sums. The uninserted physical index is their ordinary signed sum.
This separates possible cancellation across k real sectors from
interference among distinct orbits inside each sector. No
uniform occupancy or phase positivity is assumed. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

def actualNormalizedRelativeLabel(hk:0<k)(A:a^k=τ)(o:Quotient (activeWeylSetoid N k τ Y)):
    rootsOfUnity k ℂ:=
  let D:=actualNormalizedRelativeDet a o
  let nz:D≠0:=by
    intro E
    have R:=actual_normalized_relative_det_root A o
    change D^k=1 at R
    rw [E,zero_pow hk.ne'] at R
    exact zero_ne_one R
  ⟨Units.mk0 D nz,(mem_rootsOfUnity' k _).mpr (actual_normalized_relative_det_root A o)⟩

@[simp] theorem actual_normalized_relative_label_val(hk:0<k)(A:a^k=τ)(o:Quotient (activeWeylSetoid N k τ Y)):
    ((actualNormalizedRelativeLabel hk A o).val:ℂ)=actualNormalizedRelativeDet a o:=rfl

theorem actual_normalized_relative_label_eq_iff(hk:0<k)(A:a^k=τ)(o:Quotient (activeWeylSetoid N k τ Y))
    (ρ:rootsOfUnity k ℂ):
    actualNormalizedRelativeDet a o=(ρ.val:ℂ)↔actualNormalizedRelativeLabel hk A o=ρ:=by
  constructor
  · intro E
    apply Subtype.ext
    apply Units.ext
    exact E
  · intro E
    exact congrArg (fun r:rootsOfUnity k ℂ=>(r.val:ℂ)) E

theorem actual_determinant_moment_sector_decomposition(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(m:ℕ):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m=
      ∑ρ:rootsOfUnity k ℂ,(ρ.val:ℂ)^m*actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let D:X→ℂ:=actualNormalizedRelativeDet a
  unfold actualDeterminantMoment actualDeterminantSectorIndex actualAllGenusInsertedIndex
  change (∑o:X,D o^m*w o)=
    ∑ρ:rootsOfUnity k ℂ,(ρ.val:ℂ)^m*(∑o:X,(if D o=(ρ.val:ℂ) then 1 else 0)*w o)
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  let Q:=actualNormalizedRelativeLabel hk A o
  symm
  calc
    _=(Q.val:ℂ)^m*((if D o=(Q.val:ℂ) then 1 else 0)*w o):=by
      apply sum_eq_single Q
      · intro ρ _ hρ
        have E:D o≠(ρ.val:ℂ):=fun E=>hρ ((actual_normalized_relative_label_eq_iff hk A o ρ).mp E).symm
        rw [if_neg E,zero_mul,mul_zero]
      · intro E
        exact False.elim (E (mem_univ _))
    _=_:=by
      have E:(Q.val:ℂ)=D o:=actual_normalized_relative_label_val hk A o
      rw [E,if_pos rfl,one_mul]

theorem actual_determinant_sectors_full_sum(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      ∑ρ:rootsOfUnity k ℂ,actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  have E:=actual_determinant_moment_sector_decomposition (N:=N) (H:=H) hk A ny B g n Bn 0
  simp only [actual_determinant_moment_zero,pow_zero,one_mul] at E
  exact E

theorem actual_determinant_sector_center_neutral (a:ℂ)(ρ:ℂ)
    (b:rootsOfUnity k ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    (if actualNormalizedRelativeDet a (b•o)=ρ then (1:ℂ) else 0)=
      (if actualNormalizedRelativeDet a o=ρ then 1 else 0):=by
  unfold actualNormalizedRelativeDet
  rw [actual_orbital_relative_det_center b o]

theorem actual_determinant_moment_conjugate (hk:0<k)(A:a^k=τ)(T:‖τ‖=1)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))){m:ℕ}(M:m≤k):
    conj (actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a m)=
      actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a (k-m):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let ny:=unit_chemical_ne_zero U
  rw [actual_determinant_moment_sector_decomposition hk A ny B g n Bn m,
    actual_determinant_moment_sector_decomposition hk A ny B g n Bn (k-m),map_sum]
  apply sum_congr rfl
  intro ρ _
  rw [map_mul,map_pow,actual_determinant_sector_real_conj hk T U B HL]
  have E:‖(ρ.val:ℂ)‖=1:=by
    have G:‖(ρ.val:ℂ)‖^k=(1:ℝ)^k:=by rw [←norm_pow,actual_center_root_phase,norm_one,one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp G
  rw [←Complex.inv_eq_conj E,inv_pow]
  have Q:((ρ.val:ℂ)^m)*((ρ.val:ℂ)^(k-m))=1:=by
    rw [←pow_add,Nat.add_sub_of_le M,actual_center_root_phase]
  have nz:((ρ.val:ℂ)^m)≠0:=pow_ne_zero _ (Units.ne_zero ρ.val)
  have F:((ρ.val:ℂ)^m)⁻¹=(ρ.val:ℂ)^(k-m):=by
    apply mul_left_cancel₀ nz
    rw [mul_inv_cancel₀ nz,Q]
  rw [F]

#print axioms actual_determinant_sectors_full_sum
#print axioms actual_determinant_moment_sector_decomposition
#print axioms actual_determinant_moment_conjugate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
