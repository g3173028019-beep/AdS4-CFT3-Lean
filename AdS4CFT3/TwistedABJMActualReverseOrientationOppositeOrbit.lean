import AdS4CFT3.TwistedABJMActualReverseOrientationSignedWeight
import AdS4CFT3.TwistedABJMActualAllGenusCenterWeights
import AdS4CFT3.TwistedABJMActualPrincipalOrbitSubsetCount

/-! # Actual opposite-weight partner, not a center copy

At a fixed unit chemical/topological source with the
odd reverse Ramond sign, combine the actual compensated
antiunitary node exchange with the reverse-coherent
map. The resulting true regular active root has exactly
the negative of the initial full signed physical weight.
Because an active weight is nonzero and the actual
Weyl and center actions preserve full weight, this
partner is a genuinely distinct physical center orbit.
This is an exact microscopic phase competition rather
than a cancellation of artificially duplicated copies.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem reverse_coherent_fixed_opposite_active_partner(hk:0<k)(T:‖τ‖=1)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (FT:reverseCoherentTau k τ=τ)(FY:reverseCoherentFlavor Y=Y)(FH:reverseCoherentHalfLift H=H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ON:Odd N)(OF:Odd (n 0+n 1))
    {z:CoeffPoint N}(V:ActiveOriginalVacuum k τ Y z):
    ∃w:CoeffPoint N,ActiveOriginalVacuum k τ Y w∧
      rootRepresentativeWeight g n k τ Y H w= -rootRepresentativeWeight g n k τ Y H z∧
      ¬actualPrincipalActiveWeylCenterRelated k w z:=by
  let ny:=unit_chemical_ne_zero U
  obtain ⟨ell,L,Uell⟩:=unit_tau_compensation_exists hk T
  have ne:ell≠0:=by
    intro E
    rw [E,norm_zero] at Uell
    exact zero_ne_one Uell
  let v:=compensatedAntiPoint ell z
  have V':ActiveOriginalVacuum k τ Y v:=compensated_anti_preserves_active T ne L U B V
  let w:=reverseCoherentPoint v
  have W:=reverse_coherent_preserves_active ny V'
  rw [FT,FY] at W
  have C:=compensated_anti_rootRepresentativeWeight T ne L U B HL g n Bn z V.1.2.2.1 V.1.2.2.2
  have E:=reverse_coherent_root_weight (H:=H) ny g n Bn v V'.1
  have S:reverseCoherentFluxSign N n= -1:=by
    unfold reverseCoherentFluxSign
    rw [Odd.neg_one_pow (ON.mul ON),Odd.neg_one_zpow OF]
  rw [FT,FY,FH,S] at E
  have C':rootRepresentativeWeight g n k τ Y H v=conj (rootRepresentativeWeight g n k τ Y H z):=C
  rw [C',Complex.conj_conj,neg_one_mul] at E
  refine ⟨w,W,E,?_⟩
  rintro ⟨σ,π,c,hc,Lc,Uc⟩
  have nc:c≠0:=by
    intro Z
    rw [Z,zero_pow hk.ne'] at hc
    exact zero_ne_one hc
  have WY:WeylEquivalent w (actualCenterPoint c z):=by
    refine ⟨σ,π,?_,?_⟩
    · funext i
      exact Lc i
    · funext j
      exact Uc j
  have CV:=actual_center_regular_vacuum nc hc V.1
  have I:=rootRepresentativeWeight_invariant g n Bn ny B H WY W.1 CV
  rw [actual_center_rootRepresentativeWeight nc hc g n Bn z V.1.2.2.1 V.1.2.2.2] at I
  have J:rootRepresentativeWeight g n k τ Y H z≠0:=actual_active_integer_flux_weight_nonzero g n HL V
  apply J
  rw [show rootRepresentativeWeight g n k τ Y H w= -rootRepresentativeWeight g n k τ Y H z from E] at I
  linear_combination -(1/2:ℂ)*I

#print axioms reverse_coherent_fixed_opposite_active_partner
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
