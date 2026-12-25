import AdS4CFT3.TwistedABJMQuotientRepeatedDivisibility
import AdS4CFT3.TwistedABJMQuotientZeroClosed
/-! # Full original row multiplicity at finite singular limits
A moving family of genuine regular Weyl-distinct Bethe solutions
has a full symmetric quotient zero even at a finite matter-singular
limit. Thus not only the cleared scalar row equations, but the
complete characteristic divisibility and repeated-root derivative
conditions survive in that limit. This is essential at a
five-active rank-three collision (the exterior lower or upper
label duplicates a square root). No regularity assumption is
imposed on the limiting matter factors and no division by a
limiting singular scattering factor is made. -/
noncomputable section
open scoped Classical Topology Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Polynomial
variable {N:ℕ}{ι:Type*}{F:Filter ι}[NeBot F]

theorem actual_finite_limit_quotient_zero(k:ℕ)(τ:ℂ)
    (Y:ι→Flavors)(x y:ι→Fin N→ℂ)(Y₀:Flavors)(ξ η:Fin N→ℂ)
    (ny:∀a,Y₀ a≠0)(HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    quotientRows k τ Y₀ (coefficientMap (Sum.elim ξ η:CoeffPoint N))=0:=by
  let z:ι→CoeffPoint N:=fun t=>Sum.elim (x t) (y t)
  have HZ:Tendsto z F (𝓝 (Sum.elim ξ η:CoeffPoint N)):=by
    apply tendsto_pi_nhds.mpr
    rintro (i|j)
    · exact NX i
    · exact NZ j
  have Q:∀ᶠt in F,quotientRows k τ (Y t) (coefficientMap (z t))=0:=by
    filter_upwards [B,W,R,S] with t H G R S
    exact true_vacuum_zero_quotient_rows H.2 H.1 (z t) G.1 G.2 R S
  exact moving_original_quotient_zero_closed k τ Y z Y₀ _ ny HY HZ Q

theorem actual_finite_limit_row_multiplicity(k:ℕ)(τ:ℂ)
    (Y:ι→Flavors)(x y:ι→Fin N→ℂ)(Y₀:Flavors)(ξ η:Fin N→ℂ)
    (ny:∀a,Y₀ a≠0)(B₀:balanced Y₀)(HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    characteristic ξ∣lowerRowPolynomial k Y₀ η∧characteristic η∣upperRowPolynomial k τ Y₀ ξ:=by
  exact quotient_zero_full_original_divisibility ny B₀ (Sum.elim ξ η)
    (actual_finite_limit_quotient_zero k τ Y x y Y₀ ξ η ny HY NX NZ B W R S)

theorem actual_finite_limit_repeated_derivative_zero(k:ℕ)(τ:ℂ)
    (Y:ι→Flavors)(x y:ι→Fin N→ℂ)(Y₀:Flavors)(ξ η:Fin N→ℂ)
    (ny:∀a,Y₀ a≠0)(B₀:balanced Y₀)(HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    (∀i j:Fin N,i≠j→ξ i=ξ j→(lowerRowPolynomial k Y₀ η).derivative.eval (ξ i)=0)∧
    (∀i j:Fin N,i≠j→η i=η j→(upperRowPolynomial k τ Y₀ ξ).derivative.eval (η i)=0):=
  quotient_zero_repeated_root_derivatives ny B₀ (Sum.elim ξ η)
    (actual_finite_limit_quotient_zero k τ Y x y Y₀ ξ η ny HY NX NZ B W R S)

#print axioms actual_finite_limit_row_multiplicity
#print axioms actual_finite_limit_repeated_derivative_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
