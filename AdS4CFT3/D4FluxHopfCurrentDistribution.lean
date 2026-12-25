import AdS4CFT3.D4FluxHopfCurrentNormalization
import AdS4CFT3.MaxwellAction
import AdS4CFT3.CurrentPosition

/-! # The quantized integer-monopole correlator as a distribution

The physical 11d metric and six-form determine g rather than taking the
boundary coefficient as input. Glue to the IR-regular Maxwell action: every
Schwartz test function sees the Fourier kernel, including zero momentum.
For compactly supported tests away from x=0, the distribution reduces to
the usual inversion-tensor kernel. No parity-odd contact term is fixed. -/
noncomputable section
namespace AdS4CFT3.D4FluxHopfCurrentDistribution
open Real MeasureTheory Gravity CFT CFT.Spin CFT.Current Maxwell Maxwell.Action FourierTransform
open scoped SchwartzMap FourierTransform
open D4FluxHopfCurrentNormalization (totalInv CJ)
def coefficient (k N:ℕ):ℝ:=4*sqrt (2*(k:ℝ)*(N:ℝ)^3)/(3*π^3*(k:ℝ)^2)
def coupling (gInv:ℝ):ℝ:=(sqrt gInv)⁻¹
theorem positive {gInv:ℝ} (h:0<gInv):0<coupling gInv:=by unfold coupling;positivity
theorem square {gInv:ℝ} (h:0<gInv):coupling gInv^2=gInv⁻¹:=by rw [coupling,inv_pow,sq_sqrt h.le]
theorem realized {k N:ℕ} (K:0<k) (n:0<N) {R ell:ℝ} (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N) (i j:Fin 3) (f:𝓢(E3,ℂ)):
    let g:=coupling (totalInv (reducedNewton ell R k) R k)
    𝓕 ((coefficient k N:ℂ) • current i j) f=
      ∫ξ:E3,(-Scalar.momentumNorm (angular ξ)*projector (angular ξ) i j/g^2:ℝ) • f ξ :=by
  let v:=totalInv (reducedNewton ell R k) R k
  have V:0<v:=by dsimp [v];rw [D4FluxHopfCurrentNormalization.quantized K U E F];positivity
  have J:CJ v=coefficient k N:=(D4FluxHopfCurrentNormalization.two_point K U E F).1
  have h:coefficient k N=2/(π^2*coupling v^2):=by
    rw [←J,CJ,square V];field_simp [V.ne',pi_ne_zero]
  have c:(coefficient k N:ℂ)=2/((π:ℂ)^2*(coupling v:ℂ)^2):=by exact_mod_cast h
  rw [c];exact twoPoint_coefficient (positive V) i j f
theorem separated (k N:ℕ) (i j:Fin 3) (f:𝓢(E3,ℂ)) (h:HasCompactSupport (f:E3→ℂ))
    (s:(0:E3)∉tsupport (f:E3→ℂ)):
    (coefficient k N:ℂ)*current i j f=(coefficient k N:ℂ)*∫x:E3,vectorTwo 2 x.ofLp i j • f x :=by
  rw [current_restricted i j f h s]
end AdS4CFT3.D4FluxHopfCurrentDistribution
#print axioms AdS4CFT3.D4FluxHopfCurrentDistribution.realized
