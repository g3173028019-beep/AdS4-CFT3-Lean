import AdS4CFT3.D4FluxFreundRubinSpinorMassOperators
import AdS4CFT3.LensSpinorTowers

/-! # Signed AdS spinor and gravitino fields from genuine lens-space sections

The degree and Hopf congruence describe global, nonzero sections of
the chosen lens spin bundle, rather than just SO(8) weights. The old
spherical theorem differentiates an ambient monogenic polynomial and
its normal Clifford product before applying the angular Dirac operator.
Here its value on that actual jet enters both distinct four-dimensional
mass operators in the standard Freund–Rubin separation. The dimension
of the gauge-massless sector refers to the supersymmetric spin lift
(twist zero); even k may also admit the other spin structure. -/
noncomputable section
namespace AdS4CFT3.D4FluxPhysicalLensGravitini
open Gravity HopfClifford HopfSpinCover SphereSpinConnection RoundSevenDirac
open SevenSpinPolynomials SevenDiracOrbifold LensSpinorWeights LensSpinorSections LensKillingSpinors
open D4FluxFreundRubinSpinorMassOperators
abbrev sectionMode:=LensSpinorTowers.mode
theorem physical (k d:ℕ) [NeZero k] (t:ℤ) (j:Slot) (s:State) (p:Bool)
    (O:j∈s) (C:(k:ℤ)∣((d:ℤ)-(t+weight s))) (B:bit s= !p):
    ∃ h:Deck k t (sectionMode p d j s),
      (∀x:Lens k,foot k t (sectionOf h x)=x) ∧
      sectionOf h (Quotient.mk'' (axisPoint j))≠fiber k t (axisPoint j) 0 ∧
      ∀R:ℝ,R≠0→∀x:SevenSphere,
        let u:=value (normal x) (sectionMode p d j s)
        let du:=angular R (normal x) u (jet (sectionMode p d j s) (normal x))
        canonicalRS R u du=(rsMass d p:ℂ) • u ∧
          traceDirac R u du=(chiMass d p:ℂ) • u :=by
  obtain ⟨h,H,N,_,D⟩:=LensSpinorTowers.physical k d t j s p O C B
  refine ⟨h,H,N,?_⟩
  intro R hR x
  have z:LensSpinorTowers.eigenvalue p d R=angularValue d R p:=by
    cases p <;>simp [LensSpinorTowers.eigenvalue,angularValue,signed]
  apply first_order hR d p
  rw [←z]
  exact D R hR x
theorem gauge_ground (k:ℕ) [NeZero k] (R:ℝ):
    dimensionlessM 0 false=0 ∧rsMass 0 false= -1 ∧energy (rsMass 0 false)=5/2 ∧
    Module.finrank ℝ (solutionSpace R k 0)=if k≤2 then 8 else 6 :=by
  refine ⟨bottom.2.1,bottom.1,?_,standard_killing_dimension R k⟩
  norm_num [rsMass,energy]
end AdS4CFT3.D4FluxPhysicalLensGravitini
#print axioms AdS4CFT3.D4FluxPhysicalLensGravitini.physical
