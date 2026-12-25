import AdS4CFT3.TwistedABJMActualReverseOrientationFullSignedIndex

/-! The exact full physical signed index is real on unit
sources. If its reverse-orientation transformation fixes
these parameters but changes the Ramond sign, the entire
active spectrum cancels exactly, regardless of other
sector populations. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}
attribute [local irreducible] originalActiveAllGenusIndex in
set_option maxHeartbeats 400000 in
theorem reverse_coherent_fixed_source_exact_cancellation(hk:0<k)(T:‖τ‖=1)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (FT:reverseCoherentTau k τ=τ)(FY:reverseCoherentFlavor Y=Y)(FH:reverseCoherentHalfLift H=H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ON:Odd N)(OF:Odd (n 0+n 1)):
    originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H=0:=by
  let ny:=unit_chemical_ne_zero U
  let J(t:ℂ)(D:{Y:Flavors//(∀a,Y a≠0)∧balanced Y})(F:Flavors):ℂ:=
    originalActiveAllGenusIndex g n Bn N k t D.property.1 D.property.2 F
  have E: (⟨reverseCoherentFlavor Y,⟨reverse_coherent_flavor_nonzero ny,reverse_coherent_flavor_balanced B⟩⟩:
      {Y:Flavors//(∀a,Y a≠0)∧balanced Y})=⟨Y,⟨ny,B⟩⟩:=Subtype.ext FY
  have A:J (reverseCoherentTau k τ) ⟨reverseCoherentFlavor Y,⟨reverse_coherent_flavor_nonzero ny,reverse_coherent_flavor_balanced B⟩⟩ (reverseCoherentHalfLift H)=
    reverseCoherentFluxSign N n*conj (J τ ⟨Y,⟨ny,B⟩⟩ H):=
      reverse_coherent_full_index_covariance (N:=N) (k:=k) (τ:=τ) (H:=H) ny B g n Bn
  rw [FT,E,FH] at A
  have S:reverseCoherentFluxSign N n= -1:=by
    unfold reverseCoherentFluxSign
    rw [Odd.neg_one_pow (ON.mul ON),Odd.neg_one_zpow OF]
  rw [S] at A
  have C:=complete_original_all_genus_index_conj_eq (N:=N) hk T U B HL g n Bn
  change conj (J τ ⟨Y,⟨ny,B⟩⟩ H)=J τ ⟨Y,⟨ny,B⟩⟩ H at C
  rw [C] at A
  change J τ ⟨Y,⟨ny,B⟩⟩ H=0
  linear_combination (1/2:ℂ)*A

#print axioms reverse_coherent_fixed_source_exact_cancellation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
