import AdS4CFT3.MellinKOneOddMixedSpectrum
import AdS4CFT3.MellinKOneEinsteinOddSource
/-!
# Spherical low-spin mixed OPE data: finite part versus localization

ACR 2107.10274v4, (4.6), (4.9), and 2207.11138v3, RR4final3. The
ordinary low-spin odd integrals diverge. The finite *rational*
moments below are continuations of their Legendre weights, not
Lebesgue integrals at those spins. The two papers' physical results
are an independent comparison. One residual is explicitly nonzero;
this file does not set all finite/contact ambiguities to zero.
-/
namespace AdS4CFT3.MellinKOneLowSpinComparison
open Real
open MellinKOneOddMixedSpectrum (plusOdd semishortOdd gammaOdd unitOne longNorm)
open MellinOddKKHalfSpinProjection (shadow)

inductive Entry | plus0 | plus2 | semi1 | semi3 | long0 | long2 | long4 deriving DecidableEq

def evenPole : Entry→ℚ
  | .plus0=> -269877248/45 | .plus2=> -7322684358656/91875
  | .semi1=> -167914766336/315 | .semi3=> -1634776490442752/848925
  | .long0=>25509449728/15 | .long2=>166203518976/5 | .long4=>2257848479744/63

def evenRegular : Entry→ℚ
  | .plus0=> -134217728/429 | .plus2=> -229076375699456/56581525
  | .semi1=> -794568949760/29393 | .semi3=> -614077244112896/6292363
  | .long0=>359760199680/46189 | .long2=>162643071467520/96577 | .long4=>709927895040/391

/-- Cube roots of 6 in RR4final3 are converted by the identity
3·2^(1/3)/3^(2/3)=6^(1/3), not treated as a second coupling. -/
def publishedPole : Entry→ℚ
  | .plus0=> -539754496/45 | .plus2=> -14645368717312/91875
  | .semi1=> -335829532672/315 | .semi3=> -3269552980885504/848925
  | .long0=>51018899456/15 | .long2=>3*110802345984/5 | .long4=>4515696959488/63

def publishedRegular : Entry→ℚ
  | .plus0=> -1073741824/429 | .plus2=> -1832611005595648/56581525
  | .semi1=> -6356551598080/29393 | .semi3=> -4912617952903168/6292363
  | .long0=>3*2849843046400/46189 | .long2=>3*433714857246720/96577
  | .long4=>3*1893141053440/391

def oddFinite : Entry→ℚ
  | .plus0=>plusOdd 0 | .plus2=>plusOdd 2 | .semi1=>semishortOdd 1 | .semi3=>semishortOdd 3
  | .long0=>gammaOdd 0 | .long2=>gammaOdd 2 | .long4=>gammaOdd 4

def undetermined (e:Entry):ℚ:=publishedRegular e-(2*evenRegular e+oddFinite e)

/-- Fresh comparison, outside the unsubtracted spin ranges. It is
not based on the three convergent values. Every non-scalar regular
component agrees; the scalar is not silently folded into that claim. -/
theorem seven (e:Entry):publishedPole e=2*evenPole e ∧
    undetermined e=(if e=.long0 then -1075200 else 0):=by
  cases e <;> decide +kernel

theorem scalar_residual_nonzero:undetermined .long0≠0:=by rw [(seven .long0).2];norm_num

theorem scalar_difference:
    oddFinite .long0=7879671152640/46189 ∧
    publishedRegular .long0-2*evenRegular .long0=7830008739840/46189:=by decide +kernel

noncomputable section
def spherical (e:Entry):ℝ:=unitOne*((publishedPole e:ℝ)/π^2+(publishedRegular e:ℝ))
def continued (e:Entry):ℝ:=unitOne*(2*(evenPole e:ℝ)/π^2+2*(evenRegular e:ℝ)+(oddFinite e:ℝ))

theorem physical_minus_continued (e:Entry):spherical e-continued e=
    if e=.long0 then -1075200*unitOne else 0:=by
  have H:publishedRegular e=2*evenRegular e+oddFinite e+(if e=.long0 then -1075200 else 0):=by
    have D:=(seven e).2
    unfold undetermined at D
    linarith
  rw [spherical,continued,(seven e).1,H]
  split_ifs <;> push_cast <;> ring

/-- Exactly how much a *scalar-only* finite normalization must add
if one insists on the published k=1/k=2 absolute units. This is a
necessary and sufficient coefficient, not a derivation of a Wilson
coefficient from an independent localization input. -/
theorem scalar_fix (a:ℝ):continued .long0+a*unitOne=spherical .long0 ↔ a= -1075200:=by
  have E:=physical_minus_continued .long0
  simp only [if_true] at E
  have h:0<unitOne:=by unfold unitOne;positivity
  constructor
  · intro A
    apply mul_right_cancel₀ h.ne'
    linear_combination A+E
  · intro A;rw [A];linarith
end

/-- Pure R|R has a different cubic source. Its spin-zero *rational*
extension separately agrees with the localized pure-gravity result,
in the stripped odd convention: no parallel residual is present. -/
theorem pure_scalar:
    longNorm 0*shadow 2 MellinKOneEinsteinOddSource.coeff/48= -27848800/143 ∧
    (-117698560/429:ℚ)+longNorm 0*shadow 2 MellinKOneEinsteinOddSource.coeff/48=
      -201244960/429:=by decide +kernel
#print axioms seven
#print axioms pure_scalar
end AdS4CFT3.MellinKOneLowSpinComparison
