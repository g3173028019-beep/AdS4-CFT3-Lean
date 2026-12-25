import AdS4CFT3.TwistedABJMForestComponentExponents
import AdS4CFT3.TwistedABJMForestLayout
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
/-! # Actual finite forest seeds and the capacity k per component species
Choose a kth root of B^e for each signed exponent e. Distinct
center labels select exactly k amplitudes for the same component
species. Combined with the finite rank exponent gap, this gives
simultaneously Weyl-distinct lower and upper roots, and no
cross-component chiral divisors. The construction uses the actual
same a,b,τ throughout, not independent parameters per component. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex

namespace Parameters
variable {N k:ℕ}(P:Parameters N k)

def primitiveCenter (_P:Parameters N k):ℂ:=Complex.exp (2*Real.pi*Complex.I/(k:ℂ))
theorem primitiveCenter_spec:IsPrimitiveRoot P.primitiveCenter k:=
  Complex.isPrimitiveRoot_exp k P.level.ne'
theorem primitiveCenter_nz:P.primitiveCenter≠0:=
  P.primitiveCenter_spec.ne_zero P.level.ne'

def baseAmplitude(e:ℤ):ℂ:=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (P.B^e) P.level)

theorem baseAmplitude_power(e:ℤ):(P.baseAmplitude e)^k=P.B^e:=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (P.B^e) P.level)

theorem baseAmplitude_nz (e:ℤ):P.baseAmplitude e≠0:=by
  intro H
  have E:=P.baseAmplitude_power e
  rw [H,zero_pow P.level.ne'] at E
  exact zpow_ne_zero _ P.B_ne E.symm

def amplitude(e:ℤ)(r:Fin k):ℂ:=P.primitiveCenter^r.val*P.baseAmplitude e

theorem amplitude_power(e:ℤ)(r:Fin k):(P.amplitude e r)^k=P.B^e:=by
  unfold amplitude
  rw [mul_pow,←pow_mul,Nat.mul_comm r.val k,pow_mul,P.primitiveCenter_spec.pow_eq_one,
    one_pow,one_mul,P.baseAmplitude_power]
theorem amplitude_nz(e:ℤ)(r:Fin k):P.amplitude e r≠0:=
  mul_ne_zero (pow_ne_zero _ P.primitiveCenter_nz) (P.baseAmplitude_nz e)

theorem amplitude_label_injective(e:ℤ):Function.Injective (P.amplitude e):=by
  intro r s H
  unfold amplitude at H
  exact Fin.ext (P.primitiveCenter_spec.pow_inj r.isLt s.isLt (mul_right_cancel₀ (P.baseAmplitude_nz e) H))

theorem all_species_coordinates_distinct {e f p r:ℤ}{i j:Fin k}
    (U:-(N:ℤ)≤e-f∧e-f≤N)
    (H:P.coordinate (P.amplitude e i) p=P.coordinate (P.amplitude f j) r):
    e=f∧p=r∧i=j:=by
  obtain ⟨ef,pr,R⟩:=P.normalized_coordinate_equal (P.amplitude_power e i) (P.amplitude_power f j) U H
  subst f
  exact ⟨rfl,pr,P.amplitude_label_injective e R⟩

end Parameters

structure ForestSeed {N k:ℕ}{C:Type*}[Fintype C](P:Parameters N k)(S:Shape C) where
  lowerRank:S.totalLower=N
  upperRank:S.totalUpper=N
  center:C→Fin k
  differentSpecies:∀c d,S.signedExponent c=S.signedExponent d→center c=center d→c=d

namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

def componentAmplitude(c:C):ℂ:=P.amplitude (S.signedExponent c) (D.center c)
def normalizedLower(i:S.LowerVertices):ℂ:=P.coordinate (D.componentAmplitude i.1) (S.lowerLattice i.1 i.2)
def normalizedUpper(j:S.UpperVertices):ℂ:=P.coordinate (D.componentAmplitude j.1) (S.upperLattice j.1 j.2)
def lowerRoot(i:S.LowerVertices):ℂ:=D.normalizedLower i
def upperRoot(j:S.UpperVertices):ℂ:=P.b*D.normalizedUpper j

theorem componentAmplitude_power(c:C):(D.componentAmplitude c)^k=P.B^(S.signedExponent c):=
  P.amplitude_power _ _
theorem componentAmplitude_nz(c:C):D.componentAmplitude c≠0:=P.amplitude_nz _ _
theorem lowerRoot_nz(i:S.LowerVertices):D.lowerRoot i≠0:=
  P.coordinate_nonzero (D.componentAmplitude_nz i.1) _
theorem upperRoot_nz(j:S.UpperVertices):D.upperRoot j≠0:=
  mul_ne_zero P.b_ne (P.coordinate_nonzero (D.componentAmplitude_nz j.1) _)

include D in
theorem component_gap(c d:C):
    -(N:ℤ)≤S.signedExponent c-S.signedExponent d∧S.signedExponent c-S.signedExponent d≤N:=
  S.signed_exponent_gap_at_rank D.lowerRank D.upperRank c d

theorem distinct_component_amplitude(c d:C)(H:c≠d):
    S.signedExponent c≠S.signedExponent d∨D.componentAmplitude c≠D.componentAmplitude d:=by
  by_cases E:S.signedExponent c=S.signedExponent d
  · right
    intro K
    unfold componentAmplitude at K
    rw [←E] at K
    exact H (D.differentSpecies c d E (P.amplitude_label_injective _ K))
  · exact Or.inl E

theorem unequal_component_no_poles(i:S.LowerVertices)(j:S.UpperVertices)(H:i.1≠j.1):
    D.upperRoot j≠P.a*D.lowerRoot i∧D.upperRoot j≠P.b*D.lowerRoot i:=by
  obtain ⟨B,A⟩:=P.no_cross_component_poles (D.componentAmplitude_power i.1)
    (D.componentAmplitude_power j.1) (D.component_gap i.1 j.1) (D.distinct_component_amplitude _ _ H)
  exact ⟨A,B⟩

theorem lowerRoot_injective:Function.Injective D.lowerRoot:=by
  intro i j H
  have E:=P.all_species_coordinates_distinct (D.component_gap i.1 j.1) H
  have F:i.1=j.1:=D.differentSpecies _ _ E.1 E.2.2
  rcases i with ⟨c,u⟩
  rcases j with ⟨d,v⟩
  change c=d at F
  subst d
  have Z:u=v:=S.lowerLattice_injective c E.2.1
  subst v
  rfl

theorem upperRoot_injective:Function.Injective D.upperRoot:=by
  intro i j H
  have R:D.normalizedUpper i=D.normalizedUpper j:=mul_left_cancel₀ P.b_ne H
  have E:=P.all_species_coordinates_distinct (D.component_gap i.1 j.1) R
  have F:i.1=j.1:=D.differentSpecies _ _ E.1 E.2.2
  rcases i with ⟨c,u⟩
  rcases j with ⟨d,v⟩
  change c=d at F
  subst d
  have Z:u=v:=S.upperLattice_injective c E.2.1
  subst v
  rfl

/-- On the same component every collision is exactly the expected
oriented neighboring lattice pair; there is no third pole. -/
theorem same_component_B_iff(c:C)(i:Fin (S.lowerSize c))(j:Fin (S.upperSize c)):
    D.upperRoot ⟨c,j⟩=P.b*D.lowerRoot ⟨c,i⟩↔S.upperLattice c j=S.lowerLattice c i:=by
  constructor
  · intro H
    have R:D.normalizedUpper ⟨c,j⟩=D.normalizedLower ⟨c,i⟩:=mul_left_cancel₀ P.b_ne H
    have E:=P.all_species_coordinates_distinct (D.component_gap c c) R
    exact E.2.1
  · intro H
    unfold upperRoot lowerRoot normalizedUpper normalizedLower
    rw [H]

theorem same_component_A_iff(c:C)(i:Fin (S.lowerSize c))(j:Fin (S.upperSize c)):
    D.upperRoot ⟨c,j⟩=P.a*D.lowerRoot ⟨c,i⟩↔S.upperLattice c j=S.lowerLattice c i+1:=by
  have B:P.b*P.q=P.a:=by unfold Parameters.q;field_simp [P.b_ne]
  have E:P.b*P.coordinate (D.componentAmplitude c) (S.lowerLattice c i+1)=P.a*D.lowerRoot ⟨c,i⟩:=by
    rw [P.coordinate_shift,←mul_assoc,B]
    rfl
  constructor
  · intro H
    rw [←E] at H
    have R:P.coordinate (D.componentAmplitude c) (S.upperLattice c j)=
        P.coordinate (D.componentAmplitude c) (S.lowerLattice c i+1):=mul_left_cancel₀ P.b_ne H
    have Z:=P.all_species_coordinates_distinct (D.component_gap c c) R
    exact Z.2.1
  · intro H
    unfold upperRoot normalizedUpper
    rw [H,E]

include D in
theorem component_species_capacity(e:ℤ):
    Fintype.card {c:C//S.signedExponent c=e}≤k:=by
  let f:{c:C//S.signedExponent c=e}→Fin k:=fun c=>D.center c.1
  have I:Function.Injective f:=by
    intro c d H
    exact Subtype.ext (D.differentSpecies _ _ (c.2.trans d.2.symm) H)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f I

#print axioms lowerRoot_injective
#print axioms unequal_component_no_poles
#print axioms same_component_A_iff
#print axioms component_species_capacity
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

