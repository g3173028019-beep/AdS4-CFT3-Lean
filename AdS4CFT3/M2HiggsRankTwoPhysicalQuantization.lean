import AdS4CFT3.M2HiggsRankTwoMomentCone
import AdS4CFT3.M2Dunkl
/-! # Match the actual classical A₁ moment triplet with its quantum operator triplet
Both normalizations are explicit. The physical holomorphic coordinate
ring is complex; the original localization/Fermi-gas operator algebra
has its archive real form. The leading and contact equations below
are compared directly, not via any false homomorphism sending
noncommuting quantum generators to commuting polynomials. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwo
open AdS4CFT3.M2HiggsMixedTrace
open AdS4CFT3.MesonShiftTrace AdS4CFT3.M2Dunkl

private theorem up_contact {S:Type*}[Ring S](a b:S)(eq:a*b=b*(a+2)):
    a*b-b*a=2*b:=by rw [eq];noncomm_ring
private theorem down_contact {S:Type*}[Ring S](a b:S)(eq:a*b=b*(a-2)):
    a*b-b*a= -2*b:=by rw [eq];noncomm_ring

theorem true_quantum_moment_lie (c:ℝ):
    hh c*ee-ee*hh c=2*ee ∧ hh c*ff c-ff c*hh c= -2*ff c ∧ ee*ff c-ff c*ee=hh c:=by
  rw [hh_value,ff_value,ee_value]
  exact ⟨up_contact _ _ HE,down_contact _ _ (HF _),EF _⟩

/-- Includes the ordered contact 2H and the true rank-two value −1,
which selects c=−1/2 uniquely. The commuting leading Casimir is zero. -/
theorem sharp_rank_two_quantization:
    (poisson coneH coneE=2*coneE ∧ poisson coneH coneF= -2*coneF ∧
     poisson coneE coneF=coneH ∧ coneH^2+4*(coneF*coneE)=0) ∧
    (hh (-1/2)*ee-ee*hh (-1/2)=2*ee ∧ hh (-1/2)*ff (-1/2)-ff (-1/2)*hh (-1/2)= -2*ff (-1/2) ∧
     ee*ff (-1/2)-ff (-1/2)*ee=hh (-1/2)) ∧
    ∀c:ℝ,hh c^2+2*hh c+4*(ff c*ee)=sc (-1) ↔ c= -1/2:=
  ⟨classical_moment_cone,true_quantum_moment_lie _,parameter_iff⟩

/-- The normalized microscopic quotient has exactly the critical
spherical relative factor and a separate free center; combined with
the original physical A₁ chiral algebra presentation, both sides are
algebras with actual realizations rather than free symbol lists. -/
def microscopic_and_classical_factors:
    ((Source ⧸ Ideal.span ({equation}:Set Source))≃ₐ[ℂ]relativeRing 2) ×
    ((M2TensorSector.Words ⧸ M2TensorSector.nullIdeal)≃ₐ[ℝ]
      (_root_.TensorProduct ℝ M2TensorSector.A (spherical (-1/2)))):=
  ⟨physical_A1_presentation,physical_equiv⟩

#print axioms sharp_rank_two_quantization
#print axioms microscopic_and_classical_factors
end AdS4CFT3.M2HiggsRankTwo

