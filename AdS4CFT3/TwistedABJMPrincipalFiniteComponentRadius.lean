import AdS4CFT3.TwistedABJMGeneralFiniteComponentDeterminant
import AdS4CFT3.TwistedABJMPrincipalNonresonance
/-! # Physical component radius and exterior matter pressure balance

All four principal chemical fugacities have norm one. Any
actual divisor step conserves holonomy norm, so every connected
component lies on one radius even with same-node degeneracies
and unequal node ranks. Taking the norm of the actual
finite component determinant then gives the precise relation
between that radius, the absolute exterior products, the CS
level and the topological fugacity. Nothing sets the exterior
products to one on a general finite boundary. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {J:Type*}[Fintype J][DecidableEq J]

theorem principal_pole_factor_norm_one (θ:Angles)(a:Fin 4):
    ‖poleFactor (phaseFugacity θ) a‖=1:=by
  have Y:∀i:Fin 4,‖phaseFugacity θ i‖=1:=fun i=>by
    simp [phaseFugacity,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  unfold poleFactor
  split_ifs <;>simp [Y]

theorem principal_singular_step_same_radius (θ:Angles)(ξ η:J→ℂ)
    {v w:J⊕J}(H:singularStep (phaseFugacity θ) ξ η v w):
    ‖vertexValue ξ η v‖=‖vertexValue ξ η w‖:=by
  rcases v with i|j<;>rcases w with h|l
  · exact False.elim H
  · obtain ⟨a,E⟩:=H
    change ‖ξ i‖=‖η l‖
    rw [E,norm_mul,principal_pole_factor_norm_one,one_mul]
  · obtain ⟨a,E⟩:=H
    change ‖η j‖=‖ξ h‖
    rw [E,norm_mul,principal_pole_factor_norm_one,one_mul]
  · exact False.elim H

theorem principal_connected_same_radius (θ:Angles)(ξ η:J→ℂ)
    {v w:J⊕J}(H:Relation.EqvGen (singularStep (phaseFugacity θ) ξ η) v w):
    ‖vertexValue ξ η v‖=‖vertexValue ξ η w‖:=by
  induction H with
  | rel v w H=>exact principal_singular_step_same_radius θ ξ η H
  | refl=>rfl
  | symm v w H ih=>exact ih.symm
  | trans v w z H I ih hi=>exact ih.trans hi

def principalComponentRadius (θ:Angles)(ξ η:J→ℂ)(c:Component (phaseFugacity θ) ξ η):ℝ:=
  ‖vertexValue ξ η c.out‖

theorem principal_component_radius_pos (θ:Angles)(ξ η:J→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)(c:Component (phaseFugacity θ) ξ η):
    0<principalComponentRadius θ ξ η c:=by
  apply norm_pos_iff.mpr
  cases h:c.out with
  | inl i=>exact nx i
  | inr j=>exact nz j

theorem principal_component_lower_norm (θ:Angles)(ξ η:J→ℂ)
    {c:Component (phaseFugacity θ) ξ η}{i:J}
    (H:i∈lowerComponent (phaseFugacity θ) ξ η c):
    ‖ξ i‖=principalComponentRadius θ ξ η c:=
  (principal_connected_same_radius θ ξ η (chosen_component_relation (mem_filter.mp H).2)).symm

theorem principal_component_upper_norm (θ:Angles)(ξ η:J→ℂ)
    {c:Component (phaseFugacity θ) ξ η}{j:J}
    (H:j∈upperComponent (phaseFugacity θ) ξ η c):
    ‖η j‖=principalComponentRadius θ ξ η c:=
  (principal_connected_same_radius θ ξ η (chosen_component_relation (mem_filter.mp H).2)).symm

theorem principal_component_norm_pressure_balance (θ:Angles)(ξ η:J→ℂ)
    (c:Component (phaseFugacity θ) ξ η)(k:ℕ)(τ:ℂ)
    (D:let Y:=phaseFugacity θ
      let L:=lowerComponent Y ξ η c
      let U:=upperComponent Y ξ η c
      (∏i∈L,(ξ i)^k)*finiteHomogeneousLower Y ξ η L U=
        τ^U.card*(∏j∈U,(η j)^k)*finiteHomogeneousUpper Y ξ η L U):
    let Y:=phaseFugacity θ
    let L:=lowerComponent Y ξ η c
    let U:=upperComponent Y ξ η c
    let r:=principalComponentRadius θ ξ η c
    r^(k*L.card)*‖finiteHomogeneousLower Y ξ η L U‖=
      ‖τ‖^U.card*r^(k*U.card)*‖finiteHomogeneousUpper Y ξ η L U‖:=by
  dsimp only at D ⊢
  let Y:=phaseFugacity θ
  let L:=lowerComponent Y ξ η c
  let U:=upperComponent Y ξ η c
  let r:=principalComponentRadius θ ξ η c
  have A:‖∏i∈L,(ξ i)^k‖=r^(k*L.card):=by
    rw [norm_prod]
    simp only [norm_pow]
    rw [show (∏i∈L,‖ξ i‖^k)=∏i∈L,r^k from prod_congr rfl
      (fun i hi=>congrArg (·^k) (principal_component_lower_norm θ ξ η hi))]
    rw [prod_const,←pow_mul]
  have B:‖∏j∈U,(η j)^k‖=r^(k*U.card):=by
    rw [norm_prod]
    simp only [norm_pow]
    rw [show (∏j∈U,‖η j‖^k)=∏j∈U,r^k from prod_congr rfl
      (fun j hj=>congrArg (·^k) (principal_component_upper_norm θ ξ η hj))]
    rw [prod_const,←pow_mul]
  have H:=congrArg norm D
  simp only [norm_mul,norm_pow] at H
  rw [norm_prod] at A B
  simp only [norm_pow] at A B
  rw [←A,←B]
  simpa only [norm_prod,norm_pow] using H

#print axioms principal_connected_same_radius
#print axioms principal_component_norm_pressure_balance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
