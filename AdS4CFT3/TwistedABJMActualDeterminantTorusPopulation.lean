import AdS4CFT3.TwistedABJMActualDeterminantSectorCounting
import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorIndex
/-! # Actual zero-flux torus determinant index counts charge populations

For genus one and the balanced zero magnetic twist, each original
active regular Weyl residue equals exactly 1, independently of its
complex chemical phase and the chosen physical half-lifts. The
determinant projector moment is consequently the cardinality of
that genuine determinant sector. This exact counting trace exposes
the occupied sectors without any intra-sector weight interference.
The result includes the nonabelian finite-rank spectrum.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

theorem actual_torus_zero_flux_balance:
    (∑b:Fin 4,(0:ℤ))=2*(1-((1:ℕ):ℤ)):=by norm_num

theorem actual_torus_zero_flux_orbital_weight(ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight 1 (fun _=>0) actual_torus_zero_flux_balance ny B H o=1:=by
  refine Quotient.inductionOn o ?_
  intro z
  change rootRepresentativeWeight 1 (fun _=>0) k τ Y H z.val=1
  simp [rootRepresentativeWeight,actualAllGenusLiftedTerm]

theorem actual_torus_determinant_sector_is_population
    (ny:∀b,Y b≠0)(B:balanced Y)(a ρ:ℂ):
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
        actual_torus_zero_flux_balance ny B H a ρ=
      (Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ):ℂ):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  let D:X→ℂ:=actualNormalizedRelativeDet a
  let S:=univ.filter (fun o:X=>D o=ρ)
  unfold actualDeterminantSectorIndex actualAllGenusInsertedIndex
  change (∑o:X,(if D o=ρ then (1:ℂ) else 0)*
    physicalWeylOrbitalWeight 1 (fun _=>0) actual_torus_zero_flux_balance ny B H o)=_
  simp_rw [actual_torus_zero_flux_orbital_weight,mul_one]
  rw [←sum_filter]
  change (∑o∈S,(1:ℂ))=_
  let E:S≃ActualRelativeDeterminantSector N k τ Y a ρ:=
    {toFun:=fun o=>⟨o.val,(mem_filter.mp o.property).2⟩
     invFun:=fun o=>⟨o.val,mem_filter.mpr ⟨mem_univ _,o.property⟩⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  rw [sum_const,nsmul_eq_mul,mul_one,←Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem actual_torus_determinant_sector_ne_zero_iff_occupied
    (ny:∀b,Y b≠0)(B:balanced Y)(a ρ:ℂ):
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
      actual_torus_zero_flux_balance ny B H a ρ≠0↔
        ∃o:Quotient (activeWeylSetoid N k τ Y),actualNormalizedRelativeDet a o=ρ:=by
  letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
  rw [actual_torus_determinant_sector_is_population]
  constructor
  · intro E
    have C:Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)≠0:=by exact_mod_cast E
    obtain ⟨⟨o,P⟩⟩:Nonempty (ActualRelativeDeterminantSector N k τ Y a ρ):=(Nat.card_ne_zero.mp C).1
    exact ⟨o,P⟩
  · rintro ⟨o,P⟩
    have C:0<Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ):=
      Finite.card_pos_iff.mpr ⟨⟨o,P⟩⟩
    exact_mod_cast C.ne'

#print axioms actual_torus_determinant_sector_is_population
#print axioms actual_torus_determinant_sector_ne_zero_iff_occupied
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
