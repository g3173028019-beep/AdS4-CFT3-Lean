import AdS4CFT3.D4FluxHopfCurrentNormalization
import AdS4CFT3.D4FluxTopologicalCurrentDictionary

/-! # The unit-current coefficient in the charged KK scalar OPE

The oriented finite-sphere current Ward measurement fixes the three-point
coefficient in units of the scalar two-point function, but does not fix the
current norm. Insert the independently computed 11d graviphoton norm. The
explicit k² factor in the inverse current norm cancels the reduction of the
squared charge (q/k)²: only the usual √(2kN³) stress-multiplet scale remains.
The formula is for the tensor normalization with Ward residue +4π. This is
not a claim about a convention-dependent spinning conformal-block coefficient
without first translating to that block's conventions. -/
noncomputable section
namespace AdS4CFT3.D4FluxTopologicalCurrentExchange
open Real Gravity
open D4FluxTopologicalCurrentDictionary (coefficient permitted unitCharge)
open D4FluxHopfCurrentNormalization (CJ totalInv)
open D4FluxFiniteSphereCurrentWard (threeAmplitude twoPoint tensorFlux)
/-- Divide by the scalar two-point norm (one square-root per external
leg) and by the square-root of the current norm. -/
def normalized (three scalarNorm currentNorm:ℝ):ℝ:=three/(scalarNorm*sqrt currentNorm)
theorem measured_square (k:ℕ) (q:ℤ) (S J:ℝ) (s:0<S) (j:0<J):
    normalized (coefficient k q S) S J^2=(unitCharge k q:ℝ)^2/(16*π^2*J) :=by
  rw [normalized,div_pow,mul_pow,sq_sqrt j.le,coefficient]
  field_simp [s.ne',j.ne',pi_ne_zero];ring
/-- Obtain the coefficient from a measured finite-sphere surface integral,
not by presupposing a normalized value for either two-point function. -/
theorem current_channel (k N:ℕ) (q:ℤ) (H:permitted k q) (K:0<k) (n:0<N)
    (R ell:ℝ) (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N)
    (d r θ Δ S b:ℝ) (s:0<S) (a:0<r) (t:r<d)
    (W:threeAmplitude d Δ b*tensorFlux d r θ=(unitCharge k q:ℝ)*twoPoint d Δ S):
    normalized b S (CJ (totalInv (reducedNewton ell R k) R k))^2=
      3*π*(q:ℝ)^2/(64*sqrt (2*(k:ℝ)*(N:ℝ)^3)) :=by
  have L:=((D4FluxTopologicalCurrentDictionary.physical k q H d r θ Δ S b a t).2).mp W
  have J:=(D4FluxHopfCurrentNormalization.two_point K U E F).1
  have P:0<sqrt (2*(k:ℝ)*(N:ℝ)^3):=by positivity
  have B:0<CJ (totalInv (reducedNewton ell R k) R k):=by rw [J];positivity
  have Q:(q:ℝ)=(k:ℝ)*(unitCharge k q:ℝ):=by
    exact_mod_cast D4FluxTopologicalCurrentDictionary.reconstruction k q H
  rw [L,measured_square k q S _ s B,J,Q]
  have kn:(k:ℝ)≠0:=by positivity
  field_simp [pi_ne_zero,kn,P.ne'];ring
/-- The minimally charged quotient monopole has q=k upstairs. -/
theorem unit_monopole (k N:ℕ) (K:0<k) (n:0<N) (R ell:ℝ) (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N)
    (d r θ Δ S b:ℝ) (s:0<S) (a:0<r) (t:r<d)
    (W:threeAmplitude d Δ b*tensorFlux d r θ=twoPoint d Δ S):
    normalized b S (CJ (totalInv (reducedNewton ell R k) R k))^2=
      3*π*(k:ℝ)^2/(64*sqrt (2*(k:ℝ)*(N:ℝ)^3)) :=by
  have kn:(k:ℤ)≠0:=by exact_mod_cast K.ne'
  have Q:unitCharge k (k:ℤ)=1:=Int.ediv_self kn
  simpa using current_channel k N (k:ℤ) (dvd_refl _) K n R ell U E F d r θ Δ S b s a t (by simpa [Q] using W)
end AdS4CFT3.D4FluxTopologicalCurrentExchange
#print axioms AdS4CFT3.D4FluxTopologicalCurrentExchange.current_channel
