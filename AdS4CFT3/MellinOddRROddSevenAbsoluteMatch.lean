import AdS4CFT3.MellinOddRROddSevenBarnesCrossing
import AdS4CFT3.MellinOddRROddSevenGammaLadder
import AdS4CFT3.MellinOddRROddSevenPoleCancellation
import AdS4CFT3.MellinOddRROddSevenTreeNormalization
/-!
# Independent first-odd Einstein loop, its absolute dDisc, and the tree cut

The actual notebook RRfinal s=7 poles are evaluated in raw
source units. Polynomial cancellation and the two actual
positive Barnes resolvents precede the finite spin inverse.
The independent physical odd dDisc convention has an
extra 8192/(9 pi^4) overall amplitude normalization and a
factor of two for the odd double discontinuity. They are
kept explicit: this is NOT a claim that the literal notebook
RRfinal cells as printed already include that scale.
The final comparison uses only the independently computed
tree cut, not a fit to the tree spectrum.
-/
namespace AdS4CFT3.MellinOddRROddSevenAbsoluteMatch
open Real Finset MeasureTheory
open MellinOddRROddAnalyticInputs (BarnesInput GaussInput WallisInput)
open MellinOddRROddSevenBarnesTower (TailInput)
open MellinOddRROddSevenBarnesCrossing (ang angular ContourInput ParityInput normFactor ker)
open MellinOddRROddSevenGammaLadder (raw_resolvent_factor barnes_norm)
open MellinOddRROddSevenPoleCancellation (N)
open MellinOddRROddSevenTreeNormalization (shape cut)
open MellinOddKKClosedCollinearProjection (project)
noncomputable section

/-- The actual t line corresponding to the first-odd Barnes
variable z=7/4+iy. The reflected crossing uses the same
denominator after y→−y, not a fitted second transform. -/
def tLine (y:ℝ):ℂ:= -3/2+2*(y:ℂ)*Complex.I

theorem line (k:ℕ) (y:ℝ):
    tLine y-2*(N k:ℂ)=
      -2*((k:ℂ)+4-((7/4:ℂ)+y*Complex.I)):=by
  unfold tLine N;push_cast;ring

theorem line_crossed (k:ℕ) (y:ℝ):
    -3-tLine y-2*(N k:ℂ)=
      -2*((k:ℂ)+4-((7/4:ℂ)-y*Complex.I)):=by
  unfold tLine N;push_cast;ring

theorem line_nonzero (k:ℕ) (y:ℝ):tLine y-2*(N k:ℂ)≠0:=by
  intro H
  have T:=congrArg Complex.re H
  unfold tLine N at T
  simp at T
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem crossed_nonzero (k:ℕ) (y:ℝ):-3-tLine y-2*(N k:ℂ)≠0:=by
  rw [show -3-tLine y=tLine (-y) by unfold tLine;push_cast;ring]
  exact line_nonzero k (-y)

def radial :ℝ:=sqrt π*Gamma (7/2)/Gamma 3
def radialResidue :ℝ:=(-1/2:ℝ)*Gamma (-5/2)^2
def rawPrefactor :ℝ:=radial*(945/4*π)*radialResidue*(-1/2)

theorem raw_factor:rawPrefactor=63*π^3/4:=raw_resolvent_factor

/-- The raw Mellin-residue angular Taylor jet after the
polynomial terms have been canceled from the true source.
Both cross-related Gamma-contour integrals are still present. -/
def rawJetTerm (n k:ℕ):ℂ:=(rawPrefactor:ℂ)*(ang false n k+ang true n k)

theorem rawJet_summed (B:BarnesInput) (G:GaussInput) (T:TailInput)
    (C:ContourInput) (n:ℕ):HasSum (rawJetTerm n)
      (((rawPrefactor*normFactor)*(angular n:ℝ)):ℂ):=by
  have H:=(MellinOddRROddSevenBarnesCrossing.actual B G T C n).mul_left (rawPrefactor:ℂ)
  change HasSum (fun k=>(rawPrefactor:ℂ)*(ang false n k+ang true n k)) _
  simpa only [Complex.ofReal_mul,mul_assoc] using H

/-- The rational angular row is projected before returning
the exact common complex Mellin residue normalization. -/
def rawSpin (J:ℕ):ℝ:=rawPrefactor*normFactor*(project (7/2) angular J:ℝ)

theorem rawSpin_exact (P:ParityInput) (J:ℕ) (E:Even J):
    rawSpin J=(8505:ℝ)*π^4/2048*(shape J:ℝ):=by
  unfold rawSpin normFactor
  rw [raw_factor,barnes_norm,MellinOddRROddSevenBarnesCrossing.projected P J E]
  unfold shape
  push_cast
  ring

/-- ACR physical DD amplitude scale as explicitly displayed
in the independent odd-DD cells, separate from literal RRfinal. -/
def amplitudeScale :ℝ:=8192/(9*π^4)

def normalizedAmplitude (J:ℕ):ℝ:=amplitudeScale*rawSpin J

def normalizedDD (J:ℕ):ℝ:=2*normalizedAmplitude J

theorem normalized_amplitude (P:ParityInput) (J:ℕ) (E:Even J):
    normalizedAmplitude J=3780*(shape J:ℝ):=by
  unfold normalizedAmplitude amplitudeScale
  rw [rawSpin_exact P J E]
  field_simp [pi_ne_zero] <;> ring

theorem normalized_dd (P:ParityInput) (J:ℕ) (E:Even J):
    normalizedDD J=7560*(shape J:ℝ):=by
  unfold normalizedDD
  rw [normalized_amplitude P J E]
  ring

theorem match_tree_cut (P:ParityInput) (J:ℕ) (E:Even J):
    normalizedDD J=(cut J:ℝ):=by
  rw [normalized_dd P J E,MellinOddRROddSevenTreeNormalization.exact]
  push_cast
  ring

/-- Full exact evidence package: the actual source quotient
cancels under its established signed radial moment input,
the nonlocal integrated row sums under the established
Barnes/Gauss/Tail/Pfaff inputs, and its finite all-spin
projection agrees independently with the actual p=3 tree cut.
No claim about additional contact polynomials or higher odd
twists follows from this first-odd pole statement. -/
theorem first_odd_match (W:WallisInput) (B:BarnesInput) (G:GaussInput)
    (T:TailInput) (C:ContourInput) (P:ParityInput):
    (∀ y:ℝ,HasSum (MellinOddRROddSevenPoleCancellation.tail (tLine y))
      (-MellinOddRROddSevenPoleCancellation.actualSingle (tLine y))) ∧
    (∀ n:ℕ,HasSum (rawJetTerm n)
      (((rawPrefactor*normFactor)*(angular n:ℝ)):ℂ)) ∧
    (∀ l:ℕ,normalizedDD (2*l)=(cut (2*l):ℝ)):=by
  refine ⟨?_,rawJet_summed B G T C,?_⟩
  · intro y
    rw [MellinOddRROddSevenPoleCancellation.source_single]
    exact MellinOddRROddSevenPoleCancellation.cancellation W (tLine y)
  · intro l
    exact match_tree_cut P _ ⟨l,by omega⟩

#print axioms first_odd_match
end
end AdS4CFT3.MellinOddRROddSevenAbsoluteMatch
