import AdS4CFT3.TwistedABJMActualBalancedChemicalEdgeResponse
import AdS4CFT3.TwistedABJMHalfTurnPairedCrossHolonomyRows
/-! # Exact four-flavor half-turn reflection of the true matter system

The earlier paired positive angle locus is the fixed locus of
a genuine symmetry of the entire nonzero balanced flavor
torus. Reflect the four fugacities by
    Y' = (-1/Y₂,-1/Y₃,-1/Y₀,-1/Y₁).
At relative ratio -r, the four normalized Ramond-square
letters are exchanged exactly; hence M_{Y'}(-r)=M_Y(r)⁻¹
and η_{Y'}(-r)=−η_Y(r). This does not require the original
Y to be paired or to have unit norm. The standard principal
angle lift realizes this map as θ'_a=1/2−θ_{paired(a)} on the
central chamber where every θ_a lies between 0 and 1/2.
This explains the paired symmetry as an actual global flavor
reflection, rather than an accidental algebraic fixture. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def halfTurnFlavorReflection(Y:Flavors):Flavors:=![-(Y 2)⁻¹,-(Y 3)⁻¹,-(Y 0)⁻¹,-(Y 1)⁻¹]
def halfTurnFluxReflection(n:Fin 4→ℤ):Fin 4→ℤ:=![n 2,n 3,n 0,n 1]
def halfTurnHalfLiftReflection(H:Flavors):Flavors:=![I/H 2,I/H 3,I/H 0,I/H 1]

theorem half_turn_flavor_reflection_twice(Y:Flavors):halfTurnFlavorReflection (halfTurnFlavorReflection Y)=Y:=by
  funext i
  fin_cases i <;>simp [halfTurnFlavorReflection]

theorem half_turn_flavor_reflection_nonzero {Y:Flavors}(ny:∀a,Y a≠0):
    ∀a,halfTurnFlavorReflection Y a≠0:=by
  intro a
  fin_cases a <;>simp [halfTurnFlavorReflection,ny]

theorem half_turn_flavor_reflection_balanced {Y:Flavors}(B:balanced Y):
    balanced (halfTurnFlavorReflection Y):=by
  unfold balanced at B ⊢
  simp only [Fin.prod_univ_four] at B ⊢
  change (-(Y 2)⁻¹)*(-(Y 3)⁻¹)*(-(Y 0)⁻¹)*(-(Y 1)⁻¹)=1
  calc
    _=(Y 0*Y 1*Y 2*Y 3)⁻¹:=by simp only [mul_inv_rev];ring
    _=1:=by rw [B,inv_one]

theorem half_turn_flux_reflection_balanced {g:ℕ}{n:Fin 4→ℤ}(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ∑a:Fin 4,halfTurnFluxReflection n a=2*(1-(g:ℤ)):=by
  simp only [Fin.sum_univ_four] at Bn ⊢
  change n 2+n 3+n 0+n 1=_
  omega

theorem half_turn_reflected_half_lift {Y H:Flavors}(L:PhysicalHalfLift Y H):
    PhysicalHalfLift (halfTurnFlavorReflection Y) (halfTurnHalfLiftReflection H):=by
  constructor
  · intro a;fin_cases a <;>
      simp [halfTurnFlavorReflection,halfTurnHalfLiftReflection,div_pow,mul_pow,inv_pow,Complex.I_sq,L.1,div_eq_mul_inv]
  · rw [Fin.prod_univ_four]
    have E:=L.2
    rw [Fin.prod_univ_four] at E
    change I/H 2*(I/H 3)*(I/H 0)*(I/H 1)= -1
    calc
      _=I^4/(H 0*H 1*H 2*H 3):=by simp only [div_eq_mul_inv,mul_inv_rev];ring
      _=_:=by rw [E,show I^4=(I^2)^2 by ring,Complex.I_sq];norm_num

theorem half_turn_reflected_letters (Y:Flavors)(r:ℂ):
    normalizedLetter (halfTurnFlavorReflection Y) (-r) 0=normalizedLetter Y r 2∧
    normalizedLetter (halfTurnFlavorReflection Y) (-r) 1=normalizedLetter Y r 3∧
    normalizedLetter (halfTurnFlavorReflection Y) (-r) 2=normalizedLetter Y r 0∧
    normalizedLetter (halfTurnFlavorReflection Y) (-r) 3=normalizedLetter Y r 1:=by
  simp [normalizedLetter,halfTurnFlavorReflection,div_eq_mul_inv,mul_comm]

theorem actual_normalized_factor_regular_iff(Y:Flavors)(r:ℂ)(ny:∀a,Y a≠0):
    regular Y r↔∀a,normalizedMatterFactor Y r a≠0:=by
  refine ⟨actual_normalized_matter_factor_nonzero Y r ny,?_⟩
  intro E
  refine ⟨mul_ne_zero (E 2) (E 3),?_⟩
  have D0:=E 0
  have D1:=E 1
  change 1-r/Y 0≠0 at D0
  change 1-r/Y 1≠0 at D1
  rw [show 1-r/Y 0=(Y 0-r)/Y 0 by field_simp [ny 0]] at D0
  rw [show 1-r/Y 1=(Y 1-r)/Y 1 by field_simp [ny 1]] at D1
  exact mul_ne_zero (fun H=>D0 (by rw [H,zero_div])) (fun H=>D1 (by rw [H,zero_div]))

theorem half_turn_reflected_regular {Y:Flavors}(ny:∀a,Y a≠0){r:ℂ}(R:regular Y r):
    regular (halfTurnFlavorReflection Y) (-r):=by
  have F:=actual_normalized_matter_factor_nonzero Y r ny R
  apply (actual_normalized_factor_regular_iff _ _ (half_turn_flavor_reflection_nonzero ny)).mpr
  obtain ⟨A,B,C,D⟩:=half_turn_reflected_letters Y r
  intro a
  fin_cases a
  · change 1-normalizedLetter (halfTurnFlavorReflection Y) (-r) 0≠0
    rw [A];exact F 2
  · change 1-normalizedLetter (halfTurnFlavorReflection Y) (-r) 1≠0
    rw [B];exact F 3
  · change 1-normalizedLetter (halfTurnFlavorReflection Y) (-r) 2≠0
    rw [C];exact F 0
  · change 1-normalizedLetter (halfTurnFlavorReflection Y) (-r) 3≠0
    rw [D];exact F 1

theorem half_turn_reflected_matter {Y:Flavors}(ny:∀a,Y a≠0)(r:ℂ):
    matter (halfTurnFlavorReflection Y) (-r)=(matter Y r)⁻¹:=by
  obtain ⟨A,B,C,D⟩:=half_turn_reflected_letters Y r
  rw [actual_normalized_matter_factorization _ _ (half_turn_flavor_reflection_nonzero ny),
    actual_normalized_matter_factorization _ _ ny]
  unfold normalizedMatterFactor
  rw [A,B,C,D,inv_div]

theorem half_turn_reflected_tangent {Y:Flavors}(ny:∀a,Y a≠0){r:ℂ}(R:regular Y r):
    tangentEdge (halfTurnFlavorReflection Y) (-r)= -tangentEdge Y r:=by
  obtain ⟨A,B,C,D⟩:=half_turn_reflected_letters Y r
  rw [actual_slope_orientations _ _ (half_turn_reflected_regular ny R) (half_turn_flavor_reflection_nonzero ny),
    actual_slope_orientations _ _ R ny]
  dsimp only [fourSlope,orientationDifference]
  rw [A,B,C,D]
  ring

theorem paired_flavor_is_actual_half_turn_fixed {a b:ℂ}(ha:a≠0)(hb:b≠0):
    halfTurnFlavorReflection (halfTurnFlavor a b)=halfTurnFlavor a b:=by
  funext i;fin_cases i <;>simp [halfTurnFlavorReflection,halfTurnFlavor]

#print axioms half_turn_reflected_half_lift
#print axioms half_turn_reflected_matter
#print axioms half_turn_reflected_tangent
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
