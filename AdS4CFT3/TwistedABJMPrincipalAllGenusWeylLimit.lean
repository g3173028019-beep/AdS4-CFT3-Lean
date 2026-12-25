import AdS4CFT3.TwistedABJMAllGenusGaugeIndependentLimit
/-! # All integer twists on the actual positive-principal chemical chamber
The original physical chemical lift is H_a=exp(iΔ_a/2), with
Δ_a>0 and total 2π. Along any convergent true regular physical
family with balanced integral magnetic twists, the extended
quotient gauge factor and true lifted matter factors give the
actual finite pure-Weyl-limit localized term. The limit needs
no chosen continuous gauge square-root history. At genus zero
the nonzero limiting gauge factor remains an explicit condition. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N:ℕ}

theorem actual_principal_all_genus_limit {ι:Type*}{F:Filter ι}
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(k:ℕ)(τ:ℂ)
    (θ:ι→Angles)(z:ι→CoeffPoint N)(p q:ι→Fin N→ℂ)
    (θ₀:Angles)(z₀:CoeffPoint N)(p₀ q₀:Fin N→ℂ)
    (Pθ:principalAngles θ₀)(Hθ:Tendsto θ F (𝓝 θ₀))(HZ:Tendsto z F (𝓝 z₀))
    (P:∀i,p₀ i^2=lowerTuple z₀ i)(Q:∀j,q₀ j^2=upperTuple z₀ j)
    (nx:∀i,lowerTuple z₀ i≠0)(nz:∀j,upperTuple z₀ j≠0)
    (R₀:∀i j,regularEdge (phaseFugacity θ₀) (lowerTuple z₀ i) (upperTuple z₀ j))
    (gauge:extendedGaugeFactor k τ (phaseFugacity θ₀) z₀≠0∨1≤g)
    (principal:∀ᶠt in F,principalAngles (θ t))
    (S:∀ᶠt in F,solutions k τ (phaseFugacity (θ t)) (lowerTuple (z t)) (upperTuple (z t)))
    (R:∀ᶠt in F,configurationRegular (phaseFugacity (θ t)) (lowerTuple (z t)) (upperTuple (z t)))
    (W:∀ᶠt in F,Function.Injective (lowerTuple (z t))∧Function.Injective (upperTuple (z t)))
    (lifts:∀ᶠt in F,(∀i,p t i^2=lowerTuple (z t) i)∧(∀j,q t j^2=upperTuple (z t) j)):
    Tendsto (fun t=>actualAllGenusLiftedTerm g n k τ (phaseFugacity (θ t))
      (principalHalfFugacity (θ t)) (z t) (p t) (q t)) F
      (𝓝 (extendedAllGenusLiftedTerm g n k τ (phaseFugacity θ₀) (principalHalfFugacity θ₀) z₀ p₀ q₀)):=by
  exact actual_gauge_independent_all_genus_limit g n Bn k τ (phaseFugacity∘θ) (principalHalfFugacity∘θ)
    z p q (phaseFugacity θ₀) (principalHalfFugacity θ₀) z₀ p₀ q₀
    (phase_fugacity_continuous.continuousAt.tendsto.comp Hθ)
    (principal_half_fugacity_continuous.continuousAt.tendsto.comp Hθ) HZ
    (principal_half_fugacity_valid Pθ) P Q nx nz R₀ gauge
    (principal.mono (fun t h=>⟨phaseFugacity_balanced h,phaseFugacity_nonzero _⟩))
    S R W lifts

#print axioms actual_principal_all_genus_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
