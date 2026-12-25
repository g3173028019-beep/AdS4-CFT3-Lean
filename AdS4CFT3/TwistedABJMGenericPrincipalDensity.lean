import AdS4CFT3.TwistedABJMIntegerIndependentTriplesDensity
/-! # Dense integer-independent angles in the actual open principal simplex. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Filter Set
def completePrincipalAngles(x:AngleTriple):Angles:=
  ![x 0,x 1,x 2,1-x 0-x 1-x 2]
def firstThreeAngles(θ:Angles):AngleTriple:=![θ 0,θ 1,θ 2]

theorem complete_principal_angles_continuous:Continuous completePrincipalAngles:=by
  apply continuous_pi
  intro a;fin_cases a <;>simp [completePrincipalAngles] <;>fun_prop

theorem complete_first_three_of_principal {θ:Angles}(P:principalAngles θ):
    completePrincipalAngles (firstThreeAngles θ)=θ:=by
  funext a;fin_cases a <;>simp [completePrincipalAngles,firstThreeAngles]
  have H:=P.2
  rw [Fin.sum_univ_four] at H
  linarith

theorem complete_independent_angles {x:AngleTriple}(H:x∈independentAngleTriples):
    integerIndependent (completePrincipalAngles x):=by
  intro a b c d E
  exact independent_angle_triple_moment H a b c d E

theorem every_principal_angle_neighborhood_has_independent_point {θ:Angles}
    (P:principalAngles θ){S:Set Angles}(U:IsOpen S)(mem:θ∈S):
    ∃θ'∈S,principalAngles θ'∧integerIndependent θ':=by
  let x:=firstThreeAngles θ
  let T:Set AngleTriple:={y | completePrincipalAngles y∈S∧∀a:Fin 4,0<completePrincipalAngles y a}
  have X:x∈T:=by
    change completePrincipalAngles x∈S∧∀a:Fin 4,0<completePrincipalAngles x a
    rw [complete_first_three_of_principal P]
    exact ⟨mem,P.1⟩
  have openT:IsOpen T:=by
    have E:T=completePrincipalAngles ⁻¹' S ∩ ⋂a:Fin 4,{y | 0<completePrincipalAngles y a}:=by
      ext y;simp [T]
    rw [E]
    apply (U.preimage complete_principal_angles_continuous).inter
    exact isOpen_iInter_of_finite (fun a=>isOpen_lt continuous_const
      ((continuous_apply a).comp complete_principal_angles_continuous))
  obtain ⟨ε,ep,Near⟩:=Metric.isOpen_iff.mp openT x X
  obtain ⟨w,Hw,Hind⟩:=Metric.dense_iff.mp independent_angle_triples_dense x ε ep
  have HwT:w∈T:=Near Hw
  refine ⟨completePrincipalAngles w,HwT.1,⟨HwT.2,?_⟩,complete_independent_angles Hind⟩
  rw [Fin.sum_univ_four]
  simp [completePrincipalAngles] <;> ring

#print axioms every_principal_angle_neighborhood_has_independent_point
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
