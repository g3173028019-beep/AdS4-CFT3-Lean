import AdS4CFT3.TwistedABJMAllGenusWeylLimit
import AdS4CFT3.TwistedABJMPrincipalNonresonance
/-! # Gauge-lift-independent all-genus Weyl limits on physical chemical angles
A finite nonzero holonomy limit admits continuous local square-root
lifts. Actual families may use arbitrary Cartan square-root signs;
balanced integer magnetic twists cancel them exactly, so the
continuous-lift proof gives the same actual localized term.
For real principal chemical fractions the physical half-fugacity
lift is canonically exp(iΔ/2) and has total product −1.
This gives a finite pure-Weyl-limit theorem for the actual
genus and flux normalization, including sphere when the limiting
gauge determinant does not vanish. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N:ℕ}

def principalHalfFugacity(θ:Angles):Flavors:=fun a=>Complex.exp ((Real.pi:ℂ)*I*(θ a:ℂ))

theorem principal_half_fugacity_valid {θ:Angles}(P:principalAngles θ):
    PhysicalHalfLift (phaseFugacity θ) (principalHalfFugacity θ):=by
  constructor
  · intro a
    unfold principalHalfFugacity phaseFugacity
    rw [←Complex.exp_natCast_mul]
    congr 1;push_cast;ring
  · unfold principalHalfFugacity
    rw [←Complex.exp_sum,←mul_sum,←Complex.ofReal_sum,P.2,Complex.ofReal_one,mul_one,Complex.exp_pi_mul_I]

theorem principal_half_fugacity_continuous:Continuous principalHalfFugacity:=by
  unfold principalHalfFugacity
  fun_prop

theorem phase_fugacity_continuous:Continuous phaseFugacity:=by
  unfold phaseFugacity
  fun_prop

theorem actual_gauge_independent_all_genus_limit {ι:Type*}{F:Filter ι}
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(k:ℕ)(τ:ℂ)
    (Y H:ι→Flavors)(z:ι→CoeffPoint N)(p q:ι→Fin N→ℂ)
    (Y₀ H₀:Flavors)(z₀:CoeffPoint N)(p₀ q₀:Fin N→ℂ)
    (HY:Tendsto Y F (𝓝 Y₀))(HH:Tendsto H F (𝓝 H₀))(HZ:Tendsto z F (𝓝 z₀))
    (L:PhysicalHalfLift Y₀ H₀)(P:∀i,p₀ i^2=lowerTuple z₀ i)(Q:∀j,q₀ j^2=upperTuple z₀ j)
    (nx:∀i,lowerTuple z₀ i≠0)(nz:∀j,upperTuple z₀ j≠0)
    (R₀:∀i j,regularEdge Y₀ (lowerTuple z₀ i) (upperTuple z₀ j))
    (gauge:extendedGaugeFactor k τ Y₀ z₀≠0∨1≤g)
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (S:∀ᶠt in F,solutions k τ (Y t) (lowerTuple (z t)) (upperTuple (z t)))
    (R:∀ᶠt in F,configurationRegular (Y t) (lowerTuple (z t)) (upperTuple (z t)))
    (W:∀ᶠt in F,Function.Injective (lowerTuple (z t))∧Function.Injective (upperTuple (z t)))
    (lifts:∀ᶠt in F,(∀i,p t i^2=lowerTuple (z t) i)∧(∀j,q t j^2=upperTuple (z t) j)):
    Tendsto (fun t=>actualAllGenusLiftedTerm g n k τ (Y t) (H t) (z t) (p t) (q t)) F
      (𝓝 (extendedAllGenusLiftedTerm g n k τ Y₀ H₀ z₀ p₀ q₀)):=by
  let p'(t:ι)(i:Fin N):ℂ:=localGaugeLift (p₀ i) (lowerTuple z₀ i) (lowerTuple (z t) i)
  let q'(t:ι)(j:Fin N):ℂ:=localGaugeLift (q₀ j) (upperTuple z₀ j) (upperTuple (z t) j)
  have root(u:CoeffIndex N):Tendsto (fun t=>z t u) F (𝓝 (z₀ u)):=
    ((continuous_apply u).continuousAt.tendsto).comp HZ
  have HP(i:Fin N):Tendsto (fun t=>p' t i) F (𝓝 (p₀ i)):=
    localGaugeLift_tendsto _ (nx i) (root (.inl i))
  have HQ(j:Fin N):Tendsto (fun t=>q' t j) F (𝓝 (q₀ j)):=
    localGaugeLift_tendsto _ (nz j) (root (.inr j))
  have T:=actual_all_genus_lifted_limit g n k τ Y H z p' q' Y₀ H₀ z₀ p₀ q₀ HY HH HZ HP HQ
    L P Q nx nz R₀ gauge B S R W
  apply T.congr'
  filter_upwards [R,lifts] with t Rt Lt
  have pLift(i:Fin N):p' t i^2=p t i^2:=by
    rw [Lt.1 i];exact localGaugeLift_square (P i) (nx i) (Rt.1 i)
  have qLift(j:Fin N):q' t j^2=q t j^2:=by
    rw [Lt.2 j];exact localGaugeLift_square (Q j) (nz j) (Rt.2.1 j)
  have np(i:Fin N):p t i≠0:=by
    intro E;exact Rt.1 i (by rw [←Lt.1 i,E,zero_pow (by decide)])
  have nq(j:Fin N):q t j≠0:=by
    intro E;exact Rt.2.1 j (by rw [←Lt.2 j,E,zero_pow (by decide)])
  exact actual_all_genus_independent_gauge_lifts g n Bn k τ (Y t) (H t) (z t)
    (p t) (p' t) (q t) (q' t) pLift qLift np nq

#print axioms actual_gauge_independent_all_genus_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
