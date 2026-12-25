import AdS4CFT3.TwistedABJMActualUniversalRootHandleBridge
import AdS4CFT3.TwistedABJMCyclicArchivedFlavorHandle
import AdS4CFT3.TwistedFlavorPhysicalIndexCoefficient
/-! # Named archived selected sequence to current true physical orbit

This thin cross-period integration transfers the CP45 original
`full_simplex_selected_index` to the exact present active
Weyl weight, using the archived original-row and handle-element
comparison, plus the independent verified current universal
half-lift equality. It does not require a new saddle construction.
Its source is separate so an old deep historical compilation
closure is not required to use the verified CP62 conditional
competition theorem. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
open AdS4CFT3.Twisted.AlgebraicBethe
open AdS4CFT3.Twisted.AlgebraicBethe.Flavor
open AdS4CFT3.Twisted.AlgebraicBethe.Chamber
variable {k:ℕ}

theorem archived_selected_physical_Y_eq_phase(θ:Angles):
    Baryonic.physicalY (selectedPhysicalChemicalAngle θ)=phaseFugacity θ:=by
  funext a
  unfold Baryonic.physicalY Strip.phaseM Strip.imShift selectedPhysicalChemicalAngle phaseFugacity
  push_cast
  congr 1
  ring

theorem archived_selected_sequence_current_actual_orbits {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ)
    (hk:0<k):
    ∃o:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ)),
      Tendsto (fun N=>principalUniversalOrbitalScaledLog P (o N)) atTop
        (𝓝 (selectedGenusThreePhysicalCoefficient k θ)):=by
  let Δ:=selectedPhysicalChemicalAngle θ
  obtain ⟨pos,tot⟩:=selected_physical_chemical_angle_principal P
  obtain ⟨sA,sB⟩:=selected_principal_doublet_split P I
  obtain ⟨z,Z,T⟩:=FourPotential.full_simplex_selected_index k hk Δ pos tot sA sB
  have YE:Baryonic.physicalY Δ=phaseFugacity θ:=archived_selected_physical_Y_eq_phase θ
  have V(N:ℕ):ActiveOriginalVacuum k 1 (phaseFugacity θ) (hol (z N)):=by
    obtain ⟨_,rows,reg,sep,_,_,r,rp,handle⟩:=Z N
    rw [YE] at rows reg handle
    let w:CoeffPoint N:=hol (z N)
    have S:solutions k 1 (phaseFugacity θ) (lowerTuple w) (upperTuple w):=by
      constructor
      · intro i
        have E:=rows (Sum.inl i)
        rw [←archived_multiplicative_rows] at E
        exact E
      · intro j
        have E:=rows (Sum.inr j)
        rw [←archived_multiplicative_rows] at E
        exact E
    have nx(i:Fin N):lowerTuple w i≠0:=by
      intro H
      have E:=S.1 i
      unfold lowRow at E
      rw [H,zero_pow hk.ne',zero_mul] at E
      exact zero_ne_one E
    have ny(j:Fin N):upperTuple w j≠0:=by
      intro H
      have E:=S.2 j
      unfold highRow at E
      rw [H,zero_pow hk.ne',zero_mul,mul_zero] at E
      exact zero_ne_one E
    have R:configurationRegular (phaseFugacity θ) (lowerTuple w) (upperTuple w):=
      ⟨nx,ny,reg⟩
    have V1:OriginalRegularVacuum k 1 (phaseFugacity θ) w:=
      ⟨sep.1,sep.2,R,S⟩
    refine ⟨V1,?_⟩
    rw [show lowerTuple w=lowerList (hol (z N)) from rfl,
      show upperTuple w=upperList (hol (z N)) from rfl,
      genuine_archived_handle _ _ _ _ (phaseFugacity_nonzero θ) reg,handle]
    exact Complex.ofReal_ne_zero.mpr rp.ne'
  let o(N:ℕ):Quotient (activeWeylSetoid N k 1 (phaseFugacity θ)):=
    Quotient.mk _ (⟨hol (z N),V N⟩:ActiveOriginalPoint N k 1 (phaseFugacity θ))
  refine ⟨o,?_⟩
  apply T.congr
  intro N
  rw [show o N=Quotient.mk _ (⟨hol (z N),V N⟩:ActiveOriginalPoint N k 1 (phaseFugacity θ)) from rfl,
    principal_universal_actual_orbital_log_handle P]
  dsimp only
  rw [YE,show lowerTuple (hol (z N))=lowerList (hol (z N)) from rfl,
    show upperTuple (hol (z N))=upperList (hol (z N)) from rfl,
    genuine_archived_handle _ _ _ _ (phaseFugacity_nonzero θ) (YE ▸ (Z N).2.2.1)]
  rfl

theorem archived_selected_reflection_genuine_competition {k:ℕ}(hk:0<k)(Ek:Even k):
    ∃(θ:Angles)(P:principalAngles θ)(A:centralPrincipalAngles θ),
      integerIndependent θ∧
      let θ':=principalHalfTurnReflection θ
      let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
      ∃(p q:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ'))),
        Tendsto (fun N=>principalUniversalOrbitalScaledLog P' (p N)) atTop
          (𝓝 (selectedGenusThreePhysicalCoefficient k θ'))∧
        (∀ᶠN:ℕ in atTop,‖physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
          (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ') (p N)‖<
        ‖physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
          (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ') (q N)‖):=by
  obtain ⟨θ,P,A,I,G⟩:=generic_selected_reflection_shape_gap
  let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
  obtain ⟨o,S⟩:=archived_selected_sequence_current_actual_orbits P I hk
  obtain ⟨p,L⟩:=archived_selected_sequence_current_actual_orbits P' (principal_half_turn_reflection_integer_independent P I) hk
  obtain ⟨q,V⟩:=actual_reflected_competitor_eventually_strictly_larger P A hk Ek G o S p L
  exact ⟨θ,P,A,I,p,q,L,V⟩

#print axioms archived_selected_sequence_current_actual_orbits
#print axioms archived_selected_reflection_genuine_competition
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
