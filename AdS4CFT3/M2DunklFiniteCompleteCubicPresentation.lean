import AdS4CFT3.M2DunklFiniteBoundaryTransport
import AdS4CFT3.M2DunklFiniteRectangularProduct
/-! # All physical (a,b) components of the nonlinear M2 presentation
No illegal negative degree in boundary rows. The unknown interacting
period enters precisely the >=3-position low-mode contraction; in
ε₁=1 units the classical term 3b is common at every b. The result
is an action on spherical states, not injectivity of a universal algebra. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
variable {N:ℕ}

theorem arbitrary_leading_weight (a b:ℕ):
    (((a+b+1).choose a:ℂ)⁻¹)*
      (3*((a:ℂ)+b+1)*((Fintype.card (Places (a+b)):ℂ)⁻¹/2*((a:ℂ)+1)*(a+2)))*
      ((a+b+2).choose (a+2):ℂ)=3*((b:ℂ)+1):=by
  have hp:=congrArg (fun z:ℕ=>(z:ℂ)) (twice_changed_binomial (a+b+1) a)
  rw [show a+b+1-a=b+1 by omega] at hp
  have hc:=congrArg (fun z:ℕ=>(z:ℂ)) (exact_number_of_placements (a+b))
  push_cast at hp hc
  have hz:=binomial_unit (show a≤a+b+1 by omega)
  have k:=places_card_nonzero (a+b)
  rw [show a+b+1+1=a+b+2 by omega] at hp
  have chooseRow:((a:ℂ)+1)*(a+2)*((a+b+2).choose (a+2):ℂ)=
      ((a:ℂ)+b+2)*(((a+b+1).choose a:ℂ)*((b:ℂ)+1)):=by linear_combination hp
  have measure:((a:ℂ)+b+1)*(a+b+2)=2*(Fintype.card (Places (a+b)):ℂ):=by linear_combination -hc
  calc
    _=(((a+b+1).choose a:ℂ)⁻¹*3*((a:ℂ)+b+1)*(Fintype.card (Places (a+b)):ℂ)⁻¹/2)*
        (((a:ℂ)+1)*(a+2)*((a+b+2).choose (a+2):ℂ)):=by ring
    _=(((a+b+1).choose a:ℂ)⁻¹*((a+b+1).choose a:ℂ))*(3/2)*
        ((((a:ℂ)+b+1)*(a+b+2))*(Fintype.card (Places (a+b)):ℂ)⁻¹)*((b:ℂ)+1):=by
          rw [chooseRow];ring
    _=_:=by rw [inv_mul_cancel₀ hz,measure,mul_assoc (2:ℂ),mul_inv_cancel₀ k];ring

theorem normalized_boundary_ward (c:ℂ)(a b:ℕ)(small:b≤1)(P:Wave N)(sym:P.IsSymmetric):
    bracket (mixedTrace N c 3 0) (mixedTrace N c a (b+1)) P=
      (3*((b:ℂ)+1)) • mixedTrace N c (a+2) b P:=by
  have t:mixedTrace N c a (b+1)=(((a+b+1).choose a:ℂ)⁻¹) • rawMixed N c (a+b+1) a:=by
    rw [mixedTrace,Nat.add_assoc]
  have top:rawMixed N c (a+b+2) (a+2) P=
      ((a+b+2).choose (a+2):ℂ) • mixedTrace N c (a+2) b P:=by
    rw [true_trace_multiplicity,LinearMap.smul_apply,show a+b+2-(a+2)=b by omega]
  rw [normalized_momentum,t,bracket_smul_right,LinearMap.smul_apply,
    boundary_raw_ward c (a+b) a (by omega) P sym,top]
  simp only [smul_smul,Nat.cast_add]
  rw [←mul_assoc (((a+b+1).choose a:ℂ)⁻¹),arbitrary_leading_weight]

/-- All three source boundaries are spelled out on the same state
space as the full rectangular relation. -/
theorem physical_low_cubic_components (c:ℂ)(a:ℕ)(P:Wave N)(sym:P.IsSymmetric):
    bracket (mixedTrace N c 3 0) (mixedTrace N c a 0) P=0 ∧
    bracket (mixedTrace N c 3 0) (mixedTrace N c a 1) P=(3:ℂ) • mixedTrace N c (a+2) 0 P ∧
    bracket (mixedTrace N c 3 0) (mixedTrace N c a 2) P=(6:ℂ) • mixedTrace N c (a+2) 1 P:=by
  constructor
  · rw [momentum_trace_commutes,LinearMap.zero_apply]
  · constructor
    · simpa using normalized_boundary_ward c a 0 (by decide) P sym
    · have h:=normalized_boundary_ward c a 1 (by decide) P sym;norm_num at h;exact h

#print axioms physical_low_cubic_components
end AdS4CFT3.M2DunklFinite
